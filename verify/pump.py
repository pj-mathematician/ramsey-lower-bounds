"""Reconstruct the finite checks in the proof of the 25-point extension."""

from pathlib import Path
import subprocess
import tempfile
from verify import read_graph6


def graph6(order, adjacent):
    header = bytes((126, 63+(order>>12), 63+((order>>6)&63), 63+(order&63)))
    bits = ''.join('1' if adjacent(first,last) else '0' for last in range(order) for first in range(last))
    bits += '0'*(-len(bits)%6)
    return header+bytes(63+int(bits[offset:offset+6],2) for offset in range(0,len(bits),6))+b'\n'


def main():
    root = Path(__file__).resolve().parents[1]
    source = root/'graphs/R4_17_n235.g6'
    order, old = read_graph6(source)
    if order != 235:
        raise ValueError('unexpected seed')

    def chain(first, last):
        difference = (last%21-first%21)%21
        return bool(difference%3 and difference%7) if first//21==last//21 else difference in (3,6,7,12,14)

    with tempfile.TemporaryDirectory() as tmp:
        graph = Path(tmp)/'current.g6'
        exe = Path(tmp)/'literal'
        subprocess.run(['g++','-std=c++17','-O3',root/'verify/literal.cpp','-o',exe],check=True)
        graph.write_bytes(graph6(147,chain))
        subprocess.run([exe,graph,'7','12'],check=True)
        for extra in range(7):
            def edge(first, last):
                def original(site):
                    return site if site<126 else None if site<126+21*extra else site-21*extra
                low, high = original(first), original(last)
                if low is not None and high is not None:
                    return (old[low]>>high)&1
                return last < 210+21*extra and chain(first,last)
            graph.write_bytes(graph6(order+21*extra,edge))
            if extra==0 and graph.read_bytes()!=source.read_bytes():
                raise ValueError('seed differs')
            subprocess.run([exe,graph,str(10+extra),str(16+extra)],check=True)


if __name__ == '__main__':
    main()
