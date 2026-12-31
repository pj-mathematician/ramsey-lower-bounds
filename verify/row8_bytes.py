"""Compare the actual order-1016 graph to the numbered Lean construction."""

from pathlib import Path
import ast
import itertools
import json
import re
from verify import read_graph6, read_adjacency_text


def declaration(path, name):
    data, = re.findall(rf'^def {name} : List [^\n]+? := (\[[^\n]+\])$', path.read_text(), re.M)
    return ast.literal_eval(data)


def main():
    root = Path(__file__).resolve().parents[1]
    tables = root / 'lean/SqPack/T13/Opus/Label'
    rows = declaration(tables/'G816D.lean', 'rows')
    labels = declaration(tables/'Rows.lean', 'joinRows')
    order, edges = read_graph6(root/'graphs/R8_16_n1016.g6')
    if order != 1016 or edges != read_adjacency_text(root/'graphs/R8_16_n1016.adj.txt', order):
        raise ValueError('order or adjacency matrix')
    def edge(first, last):
        if last >= 992:
            record = labels[last-992]
            return (record[2] >> (first-992) if first >= 992 else record[1] >> (first%21) if first < 966 else 0) & 1
        left = first//21 if first < 966 else first-920
        right = last//21 if last < 966 else last-920
        difference = (last%21-first%21)%21
        if left == right:
            return bool(difference%3 and difference%7)
        return ((rows[left] >> (right-left)) & 1) or (last < 966 and difference in (3,6,7,12,14))
    for first, last in itertools.combinations(range(order), 2):
        if (edges[first] >> last) & 1 != edge(first, last):
            raise ValueError(f'Lean table mismatch at {first},{last}')
    record = json.loads((root/'checks/8-16/v1.1/reviewer-r20-review-blue.json').read_bytes())
    for key, size, value in [('clique',7,1), ('unjoined',15,0)]:
        sites = record[key]
        if (len(sites)!=len(set(sites)) or len(sites)!=size or not all(0<=site<order for site in sites)
                or any((edges[left] >> right) & 1 != value for left,right in itertools.combinations(sites,2))):
            raise ValueError('bad attaining set: '+key)
    print(f'{order*(order-1)//2} numbered pairs agree; red 7-set and blue 15-set present')


if __name__ == '__main__':
    main()
