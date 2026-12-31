"""Exact, opt-in backends for the four v1.1 witness layouts (GCC/libstdc++)."""

import re
import subprocess
from pathlib import Path


LAYOUTS = {(4, 15, 190): 8, (4, 17, 235): 10, (4, 18, 256): 11, (8, 16, 1016): 46}


def run(path, sizes, jobs, directory):
    clique, independent, order = sizes
    blocks = LAYOUTS[sizes]
    source = Path(__file__).resolve().parent

    def program(name):
        binary = Path(directory) / name
        if not binary.exists():
            subprocess.run(['g++', '-O3', '-std=c++17', '-fopenmp', source / (name + '.cpp'),
                            '-o', binary], check=True)
        return binary

    def check(command, code, terminal, interior=()):
        result = subprocess.run(command, stdout=subprocess.PIPE, text=True)
        lines = result.stdout.splitlines()
        if (result.returncode != code or not lines or not re.fullmatch(terminal, lines[-1])
                or any(not any(re.fullmatch(pattern, line) for line in lines) for pattern in interior)):
            raise ValueError(f'{path}: incomplete {command[0].name} check: {result.returncode}: {result.stdout[-800:]}')

    if clique == 4:
        check([program('literal'), path, str(blocks), str(independent - 1)], 0,
              rf'.+; N={order} omega=3 alpha={independent - 1}')
    else:
        check([program('wcheck'), path, str(clique), str(independent), '-j', str(jobs),
               '-gb', '2', '-side', 'clique'], 4, r'RESULT one side only: clear \(no PASS\)',
              [rf'  no {clique} pairwise joined vertices',
               rf'graph .*: {order} vertices, \d+ joined pairs; question: R\({clique},{independent}\) >= {order+1}'])
        check([program('ind48'), path, str(blocks), str(independent)], 0,
              'RESULT: no t pairwise unjoined vertices',
              [rf'{order} vertices: {blocks} blocks .+', rf'largest unjoined set {independent-1} \(.+\)'])
