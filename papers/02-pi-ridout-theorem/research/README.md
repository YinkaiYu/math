# Research Scripts

This directory contains reproducible auxiliary computations supporting [paper/main.tex](../paper/main.tex):

- [verify_block_certificate.py](verify_block_certificate.py): Independently verifies the finite fifteen-block combinatorial search in Theorem 1.4, checking that none of the $32{,}768$ binary words of length $15$ avoids all six shift-relation families in $\mathcal{F}$ (survivor counts `1, 2, 4, 6, 10, 14, 20, 20, 22, 24, 30, 24, 24, 16, 8, 0`).

Run from the repository root:

```sh
python3 research/verify_block_certificate.py
```
