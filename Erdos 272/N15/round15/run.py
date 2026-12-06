import json,os,subprocess,sys,time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
exe,folder,cap,limit,source=sys.argv[1:];Path(folder).mkdir(exist_ok=True)
def one(m):
 s=f'{m}:{4095^m}';t=time.monotonic()
 try:
  p=subprocess.run([exe,'15',cap,s],env=dict(os.environ,CERT_DIR=folder),capture_output=True,text=True,timeout=float(limit));print(m,p.returncode,p.stdout.strip(),p.stderr.strip(),round(time.monotonic()-t,2),flush=True)
 except subprocess.TimeoutExpired:print(m,'timeout',round(time.monotonic()-t,2),flush=True)
with ThreadPoolExecutor(max_workers=4) as e:list(e.map(one,json.load(open(source))))
