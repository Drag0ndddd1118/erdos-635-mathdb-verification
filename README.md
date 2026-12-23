# JSP-000516 / Erdős Problem #635 — Lean 4 Formalization

This repository contains a standalone, machine-checked Lean 4 formalization of the asymptotic resolution of **JSP-000516** ([Erdős Problem #635](https://www.erdosproblems.com/635)).

## Problem Statement

Let $t \ge 1$ be a fixed integer, and call a subset $A \subseteq \{1, \ldots, N\}$ **$t$-admissible** if whenever $a, b \in A$ satisfy $a < b$ and $b - a \ge t$, the difference $b - a$ does **not** divide $b$ (equivalently, $b - a \nmid a$). Let $F(N; t)$ denote the maximum cardinality of a $t$-admissible subset of $\{1, \ldots, N\}$.

**JSP-000516 / Erdős Problem #635** asks:
> If sufficiently large pairwise differences in an integer set never divide the larger element, is its size at most half the containing interval plus a lower-order error?
>
> That is, is it true that $|A| \le \bigl(\tfrac{1}{2} + o_t(1)\bigr) N$?

## Scope & Main Formalized Results

All target declarations live in [`JSP516.lean`](JSP516.lean) and are checked in [`Proof.lean`](Proof.lean):

| Declaration | Statement |
| --- | --- |
| `JSP516.erdos_635_asymptotic` | For every $t \ge 1$ and $\varepsilon > 0$, there exists $N_0 \in \mathbb{N}$ such that for all $N \ge N_0$ and every $t$-admissible $A \subseteq \{1, \ldots, N\}$, $|A| \le (\frac{1}{2} + \varepsilon) N$. |
| `JSP516.erdos_635_limit` | For every $t \ge 1$, $\lim_{N \to \infty} F(N; t) / N = \frac{1}{2}$. |
| `JSP516.erdos_635_quantitative` | Explicit quantitative rate (Theorem C.4.1 of arXiv:2608.16977): for every $t \ge 1$, eventually $\lceil N / 2 \rceil \le F(N; t) \le \frac{N}{2} + \frac{3 N}{\sqrt{\log \log N}}$. |
| `JSP516.erdos_635_t_eq_one` | Exact value for $t = 1$: $F(N; 1) = \lfloor (N + 1) / 2 \rfloor = \lceil N / 2 \rceil$. |
| `JSP516.erdos_635_lower_bound_t_ge_two` | Erdős's lower bound for $t \ge 2$ and $N \ge 1$: $F(N; t) \ge \lceil N / 2 \rceil + \lfloor (\lfloor \log_2 N \rfloor + 1) / 2 \rfloor$ (realized by odd integers in $\{1, \ldots, N\}$ union $\{2^{2k+1} \le N\}$), showing $o_t(1)$ cannot be replaced by $0$. |

**Scope note:** This formalization completely resolves the asymptotic density question posed in `JSP-000516` and the second question on `erdosproblems.com/635` ($|A| \le (\frac{1}{2} + o_t(1))N$, together with the explicit error rate $3N / \sqrt{\log \log N}$ and Erdős's logarithmic excess lower bound). Determining the exact lower-order error term $F(N; t) - \lceil N / 2 \rceil$ between $\frac{\log_2 N - 1}{2}$ and $\frac{3N}{\sqrt{\log \log N}}$ remains open.

## Proof Outline

The proof follows the second-moment parity-weighting argument of Theorem C.4.1 in Zheng–Zhang–Avigad–Tetali–Welleck ([arXiv:2608.16977](https://arxiv.org/abs/2608.16977), Appendix C.4), with a completely self-contained elementary proof of the prime-reciprocal lower bound $\sum_{p \le z} \frac{1}{p} \ge \log\log(z+1) - 2$:

1. **Injection on parity classes** (`even_multiples_le_missing_odd_multiples`): For every odd prime $p \ge t$, the map $a \mapsto a - p$ injects even multiples of $p$ in $A$ into odd multiples of $p$ in $\{1, \ldots, N\} \setminus A$.
2. **Weighted sum inequality**: Summing over odd primes $p \in [\max(3, t), z]$ (with $z = \lfloor N^{1/3} \rfloor$) gives $\sum_{a \in A_{\text{even}}} \omega_P(a) \le \sum_{b \in B_{\text{odd}}} \omega_P(b)$.
3. **Second-moment variance bound** (`second_moment_parity`): Expanding $\sum_{m \equiv r \pmod 2} (\omega_P(m) - \kappa)^2$ and counting multiples of $1, p, pq$ in each parity class to within $\pm 1$ yields $\le \frac{N \kappa}{2} + 2 |P|^2$.
4. **Cauchy–Schwarz** (`card_le_of_prime_set`): Combining the weighted inequality with the second-moment bound yields $|A_{\text{even}}| - |B_{\text{odd}}| \le N \sqrt{3 / \kappa}$.
5. **Elementary prime-reciprocal lower bound** (`log_log_sub_two_le_sum_prime_inv`): From $\log(z + 1) \le \sum_{m=1}^z \frac{1}{m} \le \prod_{p \le z} (1 - p^{-1})^{-1}$ and $-\log(1 - x) \le x + 2x^2$ ($0 \le x \le 1/2$), we obtain $\kappa \ge \frac{1}{2} \log\log N$ for sufficiently large $N$, concluding the proof.

## Build & Verification

- Toolchain: `leanprover/lean4:v4.34.0` (see [`lean-toolchain`](lean-toolchain))
- Mathlib commit: `5ed2965256430c3649e86755f9576b54eca72435` (see [`lakefile.toml`](lakefile.toml) and [`lake-manifest.json`](lake-manifest.json))

```bash
lake exe cache get
lake build
lake env lean Proof.lean
```

All target theorems depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]` with zero `sorry` and zero custom axioms.

## Attribution

- **Mathematical problem:** P. Erdős (~1980, letter to I. Ruzsa); R. K. Guy, *A miscellany of Erdős problems*, Amer. Math. Monthly 90(2) (1983), 118–120; I. Z. Ruzsa, *Erdős and the integers*, J. Number Theory 79 (1999), 115–163.
- **Mathematical solution:** First answered affirmatively in January 2026 by Liam Price with ChatGPT-5.2 (recorded on [erdosproblems.com/635](https://www.erdosproblems.com/635)); quantitative proof published by Z. Zheng, S. Zhang, J. Avigad, P. Tetali, and S. Welleck, *The Problem Is the Problem: Towards Scalable Mathematical Discovery*, [arXiv:2608.16977](https://arxiv.org/abs/2608.16977) (August 2026), Appendix C.4, Theorem C.4.1.
- **Lean 4 formalization:** Qin Zhao ([`@Drag0ndddd1118`](https://github.com/Drag0ndddd1118)), authored from scratch with AI assistance and machine-verified under Lean 4.34.0. No solver credit is claimed by the Lean formalization author.
