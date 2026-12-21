# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Rank eight fixed Black replies by their worst direct position. No proofs."""

import argparse
import csv
import statistics
import sys

import chess
import chess.engine

from split import opening


def compare(engine, nodes):
    engine.configure({"Threads": 1, "Hash": 32})
    print(engine.id["name"], nodes, "nodes per root", file=sys.stderr)
    writer = csv.writer(sys.stdout, delimiter="\t", lineterminator="\n")
    writer.writerow(("file", "first", "white_cp", "mate", "depth", "nodes", "best"))
    for file in chess.FILE_NAMES:
        scores = []
        for _, line in sorted(opening(file).values(), key=lambda row: row[1][0].uci()):
            board = chess.Board()
            for move in line:
                board.push(move)
            # A fresh game clears the search tables between independent roots.
            result = engine.analyse(board, chess.engine.Limit(nodes=nodes), game=object())
            score = result["score"].white()
            scores.append(score.score(mate_score=100000))
            writer.writerow((file, line[0].uci(), score.score(), score.mate(),
                             result["depth"], result["nodes"], result["pv"][0].uci()))
        print(file, "worst", max(scores), "median", statistics.median(scores),
              "above +100", sum(cp > 100 for cp in scores), file=sys.stderr, flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stockfish")
    parser.add_argument("--nodes", type=int, default=100000)
    args = parser.parse_args()
    if args.nodes < 1:
        parser.error("--nodes must be positive")
    with chess.engine.SimpleEngine.popen_uci(args.stockfish) as engine:
        compare(engine, args.nodes)
