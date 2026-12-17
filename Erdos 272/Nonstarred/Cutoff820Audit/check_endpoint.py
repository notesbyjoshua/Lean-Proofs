"""Run the Lean signature and transitive axiom checks in the staged closure."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile


BRIDGES = (
    'adjoin_transversal_pair', 'exists_first_short_thresholds',
    'shorter_core_contact_bound', 'first_empty_contact_exact',
    'exists_small_row_at_first_contact', 'large_subfamily_admissible',
    'large_card_after_at_most_one_small', 'one_avoider_excludes_counterexample',
    'replace_unique_disjoint_member', 'fixed_pair_consecutive_in_members_bound',
    'shared_interval_witness_bound', 'long_label_crooked_bound', 'rectangle_pivot_envelope',
    'two_missing_cliques_envelope', 'tail_scalar_envelope', 'large_omitter_margin',
    'cutoff_lower_construction', 'large_omitter_rounding_uniform',
    'two_point_large_exclusive_scalar_tail', 'admissible_embed_board',
    'shortCore_thresholds_embed_board', 'intrinsic_joint_charge',
    'clipped_deletion_joint_charge', 'uncovered_triples_from_scaled_loss',
    'consecutiveIntervals_sound', 'repairedTerminalGroups_cover',
)
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}


def run_lean(query):
    env = os.environ.copy()
    env['LEAN_PATH'] = env['AUDIT_BUILD'] + os.pathsep + env.get('LEAN_PATH', '')
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / 'Endpoint.lean'
        source.write_text(query, encoding='utf-8')
        proc = subprocess.run(['lean', str(source)], env=env, capture_output=True, text=True)
    print(proc.stdout, end='')
    print(proc.stderr, end='')
    proc.check_returncode()
    return proc.stdout


def check_axioms(source, names):
    result = run_lean(source + '\n'.join('#print axioms ' + name for name in names) + '\n')
    for name in names:
        prefix = re.escape(f"'{name}'")
        match = re.search(prefix + r'\s+depends on axioms:\s*\[([^]]*)\]', result)
        if match:
            used = {item.strip() for item in match[1].split(',') if item.strip()}
        elif re.search(prefix + r'\s+does not depend on any axioms', result):
            used = set()
        else:
            raise SystemExit(f'Missing axiom output for {name}')
        if used - ALLOWED:
            raise SystemExit(f'{name}: unexpected axioms {sorted(used - ALLOWED)}')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--bridges-only', action='store_true')
    args = parser.parse_args()
    imports = """import Nonstarred.Cutoff820.Replacement
import Nonstarred.Cutoff820.FixedGap
import Nonstarred.Cutoff820.Arithmetic
import Nonstarred.Cutoff820.Coverage
import Nonstarred.Cutoff820.JointCharges
"""
    if not args.bridges_only:
        imports += "import Nonstarred.OneSidedAssemblyLean.CenterAnchor\n"
    query = imports + """open Finset
open Erdos272.Nonstarred
#print Admissible
#print ExactValue
"""
    for n in (820, 999, 1000):
        query += (
            f'example : ∃ F, Admissible {n} F ∧ F.card = Nat.choose {n} 2 + 1 := '
            f'Cutoff820.cutoff_lower_construction {n} (by decide)\n'
        )
    names = tuple('Erdos272.Nonstarred.Cutoff820.' + name for name in BRIDGES)
    if not args.bridges_only:
        query += (
            'example (n : ℕ) (hn : 1220000 ≤ n) : ExactValue n (n.choose 2 + 1) := '
            'exact_refined_tail n hn\n'
        )
        names += ('Erdos272.Nonstarred.exact_refined_tail',)
    check_axioms(query, names)
    if args.bridges_only:
        return
    if not Path('Nonstarred/Cutoff820/Main.lean').is_file():
        raise SystemExit('Endpoint gate: the unconditional exact_cutoff_820 proof module is still missing.')
    source = """import Nonstarred.Cutoff820.Main
open Finset
open Erdos272.Nonstarred
example (n : ℕ) (hn : 820 ≤ n) :
    (∃ F : Finset (Finset ℕ), Admissible n F ∧ F.card = n.choose 2 + 1) ∧
    (∀ F : Finset (Finset ℕ), Admissible n F → F.card ≤ n.choose 2 + 1) :=
  exact_cutoff_820 n hn
"""
    for n in (820, 999, 1000):
        source += f'example : ExactValue {n} (Nat.choose {n} 2 + 1) := exact_cutoff_820 {n} (by decide)\n'
    check_axioms(source, ('Erdos272.Nonstarred.exact_cutoff_820',))


if __name__ == '__main__':
    main()
