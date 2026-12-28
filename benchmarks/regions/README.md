# Region benchmark

Inputs and measurements for the [region experiments](../../STRATEGY.md).
[MANIFEST.sha256](MANIFEST.sha256) pins the bytes of each file.

| File | Contents |
| --- | --- |
| [opening.jsonl](opening.jsonl) | 20 development and 100 held-out requests from PR 18, six for each first move. White defends the line in `prefix`. |
| [endings.jsonl](endings.jsonl) | 20 development and 100 held-out positions with 8 to 10 pieces, from random legal games. Their values are unknown. |
| [slider.tsv](slider.tsv) | 384 positions with a white queen, to test attacks along lines. They come from a **winning** certificate. |
| [mixed-pawns.csv](mixed-pawns.csv) | 21 triples of two safe boards and a losing mixture. |

`witness` is a cooperative line to checkmate. It proves the game is still
going at the target and says nothing about who should win. No solver may
read it.

## Check the inputs

```sh
uv run tools/region_bench.py audit
uv run tools/region_bench.py selftest
lake env lean -DwarningAsError=true checks/RegionInputs.lean
lake exe regionInputs benchmarks/regions
lake env lean -DwarningAsError=true --run checks/SliderAudit.lean benchmarks/regions/slider.tsv
```

The third command proves one development row in the kernel. The fourth runs
all 240 rows through Lean's rules and requires 240 damaged copies to fail.
Each scored defense carries its own kernel proof of its history.

## Measure

```sh
uv run tools/region_bench.py replay --family FourPawn --method explicit --fresh
uv run tools/region_bench.py evaluate --set opening --split dev --method baseline
uv run tools/region_bench.py score BASELINE/results.jsonl CANDIDATE/results.jsonl
```

- **Replays are fresh.** The driver compiles every method-specific module
  into a new folder under `.lake/regions`. Only the core library is prebuilt.
- **Memory** is the sum over the whole process tree, sampled every 50 ms.
  Resident and private committed bytes are capped separately at the smaller
  of 24 GiB and 75% of memory. Linux reports no private figure.
- **The baseline** tries one to six plies, keeps every Black move, and stops
  at a lone black king, a mate, a stalemate or a position already in the
  defense. A line that reaches the horizon proves nothing.
- `--set sample` runs three easy targets through every stage. They are never
  scored.

| Limit | Development | Held out |
| --- | ---: | ---: |
| Search per method and set | 12 min | 60 min |
| Replay per method and set | 18 min | 90 min |
| Fresh pawn replay | 90 min | |

## Baseline

Each replay used 8 workers on 24 threads with 31.4 GiB of memory. White's
defense alone is replayed, from nothing but the core library.

| Start | Entries | Fresh replay | Source bytes | Peak resident | Peak private |
| --- | ---: | ---: | ---: | ---: | ---: |
| TwoPawn | 2,048 | 101 s | 244,798 | 4.85 GiB | 3.79 GiB |
| Adjacent | 955 | 61 s | 123,304 | 4.89 GiB | 3.75 GiB |
| FourPawn | 50,268 | 2,187 s, beside other builds | 6,690,848 | 5.14 GiB | 3.89 GiB |

**The baseline solver proves 0 of 20 development targets in each set.** It
finished all six plies on every target, so more time would not help it. A
held-out score needs a method that can prove at least one development
target. None has, and the held-out cases stay unopened.

[results](results) holds one line for each development target.
