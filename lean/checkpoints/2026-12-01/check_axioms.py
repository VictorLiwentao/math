"""Build each selected solution and check its transitive Lean axioms in isolation."""
import argparse
import json
from pathlib import Path
import re
import subprocess

def main():
    checkpoint = Path(__file__).resolve().parent
    project = checkpoint.parent.parent
    records = json.loads((checkpoint / 'checked.json').read_text())['packages']
    packages = {record['package']: record for record in records}
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('packages', nargs='*', help='Package names from checked.json. Defaults to all packages.')
    args = parser.parse_args()
    selected = args.packages or list(packages)
    missing = set(selected) - packages.keys()
    if missing:
        parser.error('Unknown packages: ' + ', '.join(sorted(missing)))
    modules = list(dict.fromkeys(packages[p]['solution'] for p in selected))
    subprocess.run(['lake', 'build', *['+' + module for module in modules]], cwd=project, check=True)
    pattern = re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", re.M)
    for package in selected:
        test = checkpoint / package / 'Axioms.lean'
        proc = subprocess.run(['lake', 'env', 'lean', str(test)], cwd=project, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if proc.returncode:
            raise SystemExit(proc.stdout)
        observed = {name: set(entries.split(', ')) if entries else set() for name, entries in pattern.findall(proc.stdout)}
        expected = {name: set(entries) for name, entries in packages[package]['axioms'].items()}
        if observed != expected:
            raise SystemExit(f'{package}: recorded and observed axiom reports differ\n{proc.stdout}')
        print(f'{package}: {len(observed)} targets checked', flush=True)

if __name__ == '__main__':
    main()
