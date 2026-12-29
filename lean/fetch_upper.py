"""Materialize the pinned external dependency locally, verifying each Lean file."""
from pathlib import Path
from hashlib import sha256
from concurrent.futures import ThreadPoolExecutor
import subprocess

REV = '0d031f7212150df788f4fa38c26cfc3fc729f3d0'
BASE = ('https://raw.githubusercontent.com/AllenGrahamHart/'
        f'FormalConjectures-Bench/{REV}/formalizations/erdos953/')
ROOT = Path(__file__).resolve().parent

def fetch(line):
    name, digest = line.split()
    target = ROOT / name
    if target.exists():
        data = target.read_bytes()
    else:
        data = subprocess.check_output(['curl', '-fsSL', '--retry', '4', BASE + name])
    if sha256(data).hexdigest() != digest:
        raise ValueError(f'{name} differs from pinned source')
    if not target.exists():
        target.parent.mkdir(exist_ok=True)
        target.write_bytes(data)
    return name

if __name__ == '__main__':
    with ThreadPoolExecutor(max_workers=4) as pool:
        for name in pool.map(fetch, (ROOT / 'upper.sha256').read_text().splitlines()):
            print('Verified', name)
