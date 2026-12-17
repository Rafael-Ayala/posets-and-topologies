# Labeled partial orders and topologies

Code, data and papers for the numbers P(n) of partial orders and T(n) of topologies on n labeled points, for the values of n computed in this project. P(n) is OEIS sequence [A001035](https://oeis.org/A001035), which also counts labeled T₀ topologies, and T(n) is [A000798](https://oeis.org/A000798).

| n | P(n) | T(n) | Folder | Paper |
|---|---|---|---|---|
| 19 | 646099441937791106493755218560442089979 | 689054943207246404281592791142107048261 | [19](19) | [arXiv:2606.31526](https://arxiv.org/abs/2606.31526) |
| 20 | 2318349898859360533546006682188851320190219 | 2444993644239788020763559347254270305422234 | [20](20) | [arXiv:2612.07927](https://arxiv.org/abs/2612.07927) |
| 22 | 71555924581522336649448907874459537213444374743303 | 74185407413107857526886872764874547923913665447071 | [22](22) | [arXiv:2612.23733](https://arxiv.org/abs/2612.23733) |
| 23 | 612405631452327157459081235576047468223084104342818019 | 630829402956356300539326213325419947169273493473243744 | [23](23) | [23/paper/p23.pdf](23/paper/p23.pdf) |

The values for 21 points were computed by L. Li. [Repository](https://github.com/LimLi0930/posets-and-topologies-21)

## Layout

Each folder is a complete deposit for one value of n, with its own README, license and data. The folders for 19, 20 and 22 points are also available as separate repositories. The 23-point files are included here.

| Folder | Separate repository |
|---|---|
| [19](19) | [posets-and-topologies-19](https://github.com/Rafael-Ayala/posets-and-topologies-19) |
| [20](20) | [posets-and-topologies-20](https://github.com/Rafael-Ayala/posets-and-topologies-20) |
| [22](22) | [posets-and-topologies-22](https://github.com/Rafael-Ayala/posets-and-topologies-22) |
| [23](23) | — |

## Verify the numbers

Run the commands of a folder from inside that folder. Where its README says "repository root", read "this folder". For example, the 23-point result is rebuilt from its table in a few seconds with Python 3.8 or newer.

```sh
cd 23
python3 scripts/verify_table.py data/W23.tsv
```

The folders 20, 22 and 23 record the digests of their files in a file `SHA256SUMS`. Run `shasum -a 256 -c SHA256SUMS` (or `sha256sum -c SHA256SUMS` on Linux) from inside the folder.

## License

Each folder has its own license terms in its `LICENSE` file, and notices for the data and for third-party material where they apply.
