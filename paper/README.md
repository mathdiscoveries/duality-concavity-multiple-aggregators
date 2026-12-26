# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact computation script for the yield-multiple duality paper. | Sections 1, 8, 9 | 1 s |
| `paper/figures/discovery_architecture.py` | Section 1 figure: discovery and logical proof architecture of the paper. | not named in the text | 1 s |
| `paper/figures/hero.py` | Page-1 graphical abstract: duality-distortion dichotomy and survival frontier. | not named in the text | 1 s |
| `paper/figures/survival_gaps.py` | Body figure: exact survival-factor slack between B_n and Q_n^* across n. | not named in the text | 1 s |
| `paper/figures/zero_earnings_cliffs.py` | Body figure: zero-earnings cliffs vs. | not named in the text | 1 s |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |

## What rests on a program

The paper's list of its claims ties no statement to a program.

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
They need Python 3 and matplotlib, numpy.

These files belong to the edition 2026-12-22-v3 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `27813fed99ca31a7ba7b54c0931402c91fc829bb7874b04ce6de2fe1179f6802`; of this copy: `18d398f8815b847e5b996ed311ca7bb018f6975211e7d2ddb84673e787688c9e`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
