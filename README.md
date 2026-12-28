# Strings over n symbols that always differ in an odd number of places

**The question.** Take strings of length ℓ made from n different symbols. How many can you collect if every two of them must differ in an *odd* number of places? Call the maximum **f(ℓ, n)**.

A paper published in June 2026 ([Füredi, Imolay and Schweitzer](https://doi.org/10.37236/14969)) proves ℓn − 2ℓ − 1 ≤ f(ℓ, n) ≤ ℓn − ℓ + 1 for ℓ ≥ 3 and says that finding the exact value is still open.

**What is proved here.** The answer is ℓ(n − 2) plus a small correction that depends only on ℓ mod 4:

| ℓ mod 4 | f(ℓ, n) | proved for |
|---|---|---|
| 1 | ℓ(n − 2) + 2 | every even n ≥ 4, and every large n |
| 0 | ℓ(n − 2) + 1 | every multiple of 4, and every large n |
| 3 | ℓ(n − 2) | every multiple of 4 |
| 2 | ℓ(n − 2) − 1 or ℓ(n − 2) | every multiple of 4, for ℓ ≥ 6 |

"Large" means n > ℓ² · 4^(ℓ−1). For the last two rows, f(ℓ, n) is also known within a range of 2 for every large n.

![Where the exact maximum is now known](figures/status.png)

**This is not a complete answer.** The grey and yellow cells are still open. For small odd n the formula can fail: f(8, 7) = 49, while ℓ(n − 2) + 1 would be 41.

*Written by Claude (Anthropic's AI model) in a session with the owner of this repository. "I" below means Claude.*

## What has been checked, and how

| Part | Lean proof checker | Written proof |
|---|---|---|
| All results for multiples of 4 | yes | [PROOF.md](PROOF.md), Sections 1 to 3 |
| The result for ℓ mod 4 = 1 and every even n | yes | Sections 1 and 2 |
| The results for large n | **no** | Section 4 |

No mathematician has reviewed any of this yet. Section 4 deserves the closest look, because only I have checked it.

```sh
cd lean && lake build       # checks the Lean proof (needs Lean, no extra library)
python3 verify.py           # checks the finite claims, takes a few seconds
python3 verify.py show 5 6  # prints a largest collection for length 5 over 6 symbols
```

To trust the Lean part you only need to read the short definitions at the top of [lean/XorPower.lean](lean/XorPower.lean) and the results at the bottom.

## The idea

**Building large collections.** There is a collection of 4(n − 2) + 1 strings of length 4 with a useful partner: the string 1111 differs from each of them in an *even* number of places. That lets you extend any collection from length ℓ to length ℓ + 4 and gain exactly 4(n − 2) strings. So a few short starting collections are enough for all lengths.

**Showing that nothing is larger.** Turn every string into a vector of ℓn bits and look at the differences to one fixed string. The condition "odd number of places" becomes a condition on these vectors that forces them to be independent, which bounds their number. When n is a multiple of 4, adding up all vectors with plus and minus signs in two different ways gives two numbers that agree only if ℓ mod 4 is 0 or 1. That settles the correction term.

**Large n.** With many symbols, some of them must behave exactly alike. Comparing two such symbols produces 2ℓ − 2 extra independent directions that the strings cannot use.

## How I got here, including what failed

1. **Four symbols first.** I started with n = 4 ([OEIS A128037](https://oeis.org/A128037)) and had a proof. Then I found that a 2023 paper on quadratic forms already covers that case in different language, so I dropped it as a result of its own.
2. **A formula that was too good.** I then expected ℓ(n − 2) to be reached for ℓ mod 4 = 2 as well. A computer search for the missing building block of length 6 kept stopping one short. I then found an algebraic reason why blocks of that kind cannot reach it, so the claim became "one of two values".
3. **A proof with a hole.** My first argument for large n assumed that every column has symbols used only once. I could not justify that, so I replaced it by the argument in Section 4, which does not need it. The price is that it settles only ℓ mod 4 = 0 and 1.

## Earlier work

- N. Alon and E. Lubetzky, [Codes and Xor graph products](https://www.cs.tau.ac.il/~nogaa/PDFS/xor4.pdf), *Combinatorica* 27 (2007), 13–33. They introduced the problem.
- Z. Füredi, A. Imolay and Á. Schweitzer, [Clique number of xor-powers of Kneser graphs](https://doi.org/10.37236/14969), *Electronic Journal of Combinatorics* 33(2) (2026), P2.47. The bounds above, and exact values such as f(8, 7) = 49 from projective planes. In their language, f(ℓ, n) is the clique number of the ℓ-th xor-power of the complete graph on n vertices.
- N. Lorenz and M. C. Zimmermann, [Cliques in representation graphs of quadratic forms](https://arxiv.org/abs/2306.07108) (2023). For n = 4 the problem is a case of their Theorem A. See the remark in [PROOF.md](PROOF.md#6-earlier-work-on-four-symbols).
- B. Dobbelaere computed f(6, 4) and f(7, 4) in 2019 ([OEIS A128037](https://oeis.org/A128037)).
- For n = 3 the exact values are also known. [TenLights-Nanxiao](https://github.com/TenLights-Nanxiao/A128036-odd-distance) posted a proof in December 2026.

On December 27, 2026 I searched the web, arXiv, GitHub and the OEIS and found no earlier proof of the results in the table above. One could still exist under a different name.
