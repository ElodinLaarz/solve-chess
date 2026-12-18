# /// script
# requires-python = ">=3.10"
# dependencies = ["chess==1.11.2"]
# ///
"""Render a chess position or print commit-pinned Markdown for a pull request."""

import argparse
from pathlib import Path
import re
import subprocess
from xml.etree import ElementTree as ET

import chess
import chess.svg


ROOT = Path(__file__).resolve().parents[1]
BOARDS = Path("docs/boards")
REPO = "ElodinLaarz/solve-chess"
SVG = "http://www.w3.org/2000/svg"
ET.register_namespace("", SVG)
ET.register_namespace("xlink", "http://www.w3.org/1999/xlink")


def path_for(name):
    if not re.fullmatch(r"[a-z0-9]+(-[a-z0-9]+)*", name):
        raise ValueError("Use lowercase letters, digits and single hyphens in the board name")
    return BOARDS / (name + ".svg")


def move(board, token):
    # parse_san accepts coordinate moves as well as notation such as Qc7+.
    parsed = board.parse_san(token)
    if not parsed:
        raise ValueError("Null moves do not describe legal play")
    return parsed


def render(fen=None, moves=(), arrow=None, fresh=False):
    if fen is not None and len(fen.split()) != 6:
        raise ValueError("Supply all six FEN fields, including the turn and halfmove clock")
    board = chess.Board(fen if fen is not None else chess.STARTING_FEN)
    if not board.is_valid():
        raise ValueError(f"Invalid chess position ({board.status()!r})")
    for token in moves:
        board.push(move(board, token))
    # A FEN alone has no repetition history. Count only from a known start.
    seen = "?"
    if fen is None or fresh:
        count = 1
        while board.is_repetition(count + 1):
            count += 1
        seen = str(count)

    turn = "White" if board.turn else "Black"
    candidate = move(board, arrow) if arrow else None
    san = board.san(candidate) if candidate else ""
    arrows = [chess.svg.Arrow(candidate.from_square, candidate.to_square,
                              color="#cf521b")] if candidate else []
    state = board.fen(en_passant="fen")
    placement, _, rights, ep, clock, _ = state.split()
    title = f"{turn} to move. "
    if len(board.piece_map()) <= 8:
        title += " ".join(
            f"{'White' if piece.color else 'Black'} {chess.piece_name(piece.piece_type)} "
            f"on {chess.square_name(sq)}."
            for sq, piece in sorted(board.piece_map().items())
        )
    else:
        title += f"Board {placement}."
    title += f" Halfmove clock {clock}. Occurrences {seen}. Castling {rights}. En passant {ep}."
    if san:
        title += f" Arrow {san}."

    grid = ET.fromstring(chess.svg.board(
        board, lastmove=board.peek() if board.move_stack else None,
        check=board.king(board.turn) if board.is_check() else None, arrows=arrows,
        colors={"square light": "#f5f1df", "square dark": "#86aa9e",
                "square light lastmove": "#ffdf85", "square dark lastmove": "#dfbd57",
                "margin": "#203538", "coord": "#f4f3e9"},
    ))
    # Draw the pieces over the arrow so a one-square move doesn't hide its king.
    for piece in grid.findall(f"{{{SVG}}}use"):
        grid.remove(piece)
        grid.append(piece)
    # A nested viewport keeps the board and its coordinates together.
    grid.attrib.update(x="0", y="44", width="390", height="390")
    root = ET.Element("svg", {"width": "350", "height": "423", "viewBox": "0 0 390 471",
                              "font-family": "DejaVu Sans, Arial, sans-serif"})
    ET.SubElement(root, "title").text = title
    ET.SubElement(root, "desc").text = (
        f"FEN {state}. Rendered by python-chess with pieces by Colin M.L. Burnett."
    )
    ET.SubElement(root, "rect", width="390", height="471", fill="#203538", rx="10")
    ET.SubElement(root, "circle", cx="23", cy="24", r="8", stroke="#f5f1df",
                  fill="#fff" if board.turn else "#0c1314")
    ET.SubElement(root, "text", x="42", y="30", fill="#fff",
                  attrib={"font-size": "18", "font-weight": "bold"}).text = turn + " to move"
    if san:
        ET.SubElement(root, "text", x="375", y="30", fill="#ffbd85",
                      attrib={"text-anchor": "end", "font-size": "18",
                              "font-weight": "bold"}).text = san
    root.append(grid)
    for x, label in [(15, f"Clock {clock}"), (123, f"Seen {seen}"),
                     (208, f"Castling {rights}"), (332, f"EP {ep}")]:
        ET.SubElement(root, "text", x=str(x), y="457", fill="#f5f1df",
                      attrib={"font-size": "14"}).text = label
    ET.indent(root)
    return ET.tostring(root, encoding="unicode") + "\n"


def markdown(svg, url):
    title = ET.fromstring(svg).findtext(f"{{{SVG}}}title")
    return f"![{title}]({url})"


def pr_link(path):
    # Read the published version's title, never an uncommitted working copy.
    def git(*args):
        return subprocess.check_output(["git", *args], cwd=ROOT)

    sha = git("rev-parse", "HEAD").decode().strip()
    svg = git("show", f"{sha}:{path.as_posix()}").decode()
    if (ROOT / path).read_text(encoding="utf-8") != svg:
        raise ValueError(f"Commit changes to {path} before generating its PR link")
    return markdown(svg, f"https://raw.githubusercontent.com/{REPO}/{sha}/{path.as_posix()}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="action", required=True)
    draw = commands.add_parser("render", help="Write an SVG and print repo-relative Markdown")
    draw.add_argument("name")
    draw.add_argument("--fen", help="Six-field FEN, defaults to the standard opening")
    draw.add_argument("--moves", nargs="+", default=[], help="Play these SAN or UCI moves")
    draw.add_argument("--arrow", help="Show a legal candidate move without playing it")
    draw.add_argument("--fresh", action="store_true", help="Start counting occurrences at the FEN")
    pr = commands.add_parser("pr", help="Print Markdown for boards committed at HEAD")
    pr.add_argument("names", nargs="+")
    args = parser.parse_args()
    try:
        if args.action == "pr":
            for name in args.names:
                print(pr_link(path_for(name)))
        else:
            path = path_for(args.name)
            svg = render(args.fen, args.moves, args.arrow, args.fresh)
            (ROOT / path).parent.mkdir(parents=True, exist_ok=True)
            (ROOT / path).write_text(svg, encoding="utf-8", newline="\n")
            print(markdown(svg, path.as_posix()))
    except (ValueError, OSError, subprocess.CalledProcessError) as err:
        parser.error(str(err))


if __name__ == "__main__":
    main()
