import os
import re
import subprocess
from pathlib import Path

root = Path.cwd().resolve()
out = Path(os.environ['AUDIT_BUILD']).resolve()
env = os.environ.copy()
env['LEAN_PATH'] = str(out) + os.pathsep + env.get('LEAN_PATH', '')
seen, active, order = set(), set(), []
local_prefixes = {'Nonstarred', 'Optional', 'ErdosReplay', 'N13N14Math', 'AnchorCompute', 'ReplayShared'}

def strip_comments(text):
    # Preserve line boundaries; Lean permits nested block comments.
    result, depth, i = [], 0, 0
    while i < len(text):
        if text.startswith('/-', i):
            depth += 1
            result.append(' ')
            i += 2
        elif depth and text.startswith('-/', i):
            depth -= 1
            result.append(' ')
            i += 2
        elif depth:
            if text[i] == '\n':
                result.append('\n')
            i += 1
        elif text.startswith('--', i):
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        else:
            result.append(text[i])
            i += 1
    if depth:
        raise RuntimeError('Unclosed block comment')
    return ''.join(result)

def source_for(module):
    rel = Path(*module.split('.')).with_suffix('.lean')
    # The audited Nonstarred and Optional modules are at the Lake root.
    # The finite N13N14 library has a separate source directory.
    direct = root / rel
    fallback = root / 'N13N14' / rel
    if direct.is_file():
        return direct
    if fallback.is_file():
        return fallback
    if module.split('.')[0] in local_prefixes:
        raise FileNotFoundError(f'Missing local source: {module}')
    return None  # Lean, Mathlib or another pinned Lake dependency

def visit(module):
    if module in seen:
        return
    if module in active:
        raise RuntimeError(f'Local import cycle: {module}')
    src = source_for(module)
    if src is None:
        return
    active.add(module)
    # Imports must appear in the Lean header, before declarations.
    header = strip_comments(src.read_text(encoding='utf-8'))
    imports = []
    for line in header.splitlines():
        line = line.strip()
        if not line or line == 'prelude':
            continue
        match = re.fullmatch(r'(?:public\s+)?(?:meta\s+)?import\s+(.+)', line)
        if not match:
            break
        for dep in match.group(1).split():
            if not re.fullmatch(r'[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*', dep):
                raise RuntimeError(f'Unrecognized import {dep!r} in {src}')
            visit(dep)
            imports.append(dep)
    dependencies[module] = tuple(order_dep for order_dep in imports if order_dep in seen)
    active.remove(module)
    seen.add(module)
    order.append(module)

from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait
dependencies = {}
for module in os.environ['AUDIT_ROOTS'].split():
    visit(module)

def build(module):
    src = source_for(module)
    dest = out / Path(*module.split('.')).with_suffix('.olean')
    dest.parent.mkdir(parents=True, exist_ok=True)
    # Match the targeted kernel replay. Parallelism belongs to the dependency
    # scheduler. Each module elaborates sequentially on a 64 MiB stack.
    cmd = ['lean', '-s', '65536', '-j', '1', '-DElab.async=false']
    if src.is_relative_to(root / 'N13N14'):
        cmd += ['-R','N13N14']
    print('START',module,flush=True)
    p = subprocess.run(cmd + ['-o',str(dest),str(src.relative_to(root))],cwd=root,env=env,
                       capture_output=True,text=True)
    print('BUILD',module,'\n'+p.stdout+p.stderr,flush=True)
    p.check_returncode()
    return module

remaining = set(order)
done = set()
def priority(module):
    # Check the generic lemmas and a small direct batch before larger tables.
    generated = '.AllOrders.Generated.' in module
    return (generated, generated and '.Costs0_' in module, module)


workers = int(os.environ.get("AUDIT_JOBS", "2"))
with ThreadPoolExecutor(max_workers=workers) as pool:
    pending = set()
    while remaining or pending:
        ready = sorted((module for module in remaining if all(dep in done for dep in dependencies[module])),
                       key=priority)
        for module in ready[:workers-len(pending)]:
            remaining.remove(module)
            pending.add(pool.submit(build,module))
        if not pending:
            raise RuntimeError("Missing dependency in local Lean closure")
        completed,pending = wait(pending,return_when=FIRST_COMPLETED)
        for result in completed: done.add(result.result())
print('Closure:', '\n'.join(order))
