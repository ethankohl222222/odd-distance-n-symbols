# Strings over n symbols that always differ in an odd number of places

**The question.** Take strings of length ℓ made from n different symbols. How many can you collect if every two of them must differ in an *odd* number of places? Call the maximum **f(ℓ, n)**.

A paper published in June 2026 ([Füredi, Imolay and Schweitzer](https://doi.org/10.37236/14969)) proves ℓn − 2ℓ − 1 ≤ f(ℓ, n) ≤ ℓn − ℓ + 1 for ℓ ≥ 3 and says that finding the exact value is still open.

**What is proved here.** For an even number of symbols, the answer is ℓ(n − 2) plus a small correction:

| ℓ mod 4 | n = 8, 12, 16, … | n = 6, 10, 14, … |
|---|---|---|
| 0 | ℓ(n − 2) + 1 | ℓ(n − 2) + 1 |
| 1 | ℓ(n − 2) + 2 | ℓ(n − 2) + 2 |
| 2 | ℓ(n − 2) − 1, for ℓ ≥ 6 | ℓ(n − 2) + 1, from length L(n) on. At length 6 it is ℓ(n − 2) − 1 for n ≥ 10 |
| 3 | ℓ(n − 2) | ℓ(n − 2) + 2, from length L(n) on |

So for n = 8, 12, 16, … the formula is complete: it holds at every length except 2. For n = 6, 10, 14, … it says +1 for even and +2 for odd lengths, once the strings are long enough. L(n) = n when n − 1 is a prime power (n = 6, 10, 14, 18, 26, 30, …). It exists for every n by Dirichlet's theorem on primes, but can be larger: L(22) = 510. Six symbols are settled at every length ([PROOF.md](PROOF.md#9-even-n-the-remaining-cases), Section 9). For n = 4 the values were already known ([OEIS A128037](https://oeis.org/A128037)).

**Length 6** is settled for every even n: f(6, n) = 6(n − 2) − 1 for n ≥ 8, for example f(6, 10) = 47 ([PROOF.md](PROOF.md#11-length-6), Section 11). For n = 10, 14, 18, … the lengths 7 ≤ ℓ < L(n) with ℓ mod 4 = 2 or 3 are still open. The first such case is f(7, 10), which is 56 or 58. It cannot be 57: for odd ℓ and even n, a collection of ℓ(n − 2) + 1 strings can always be extended (Section 12.1, checked by Lean).

For odd n, rows 0 and 1 also hold once n > ℓ² · 4^(ℓ−1) (Section 4). **Length 4** is settled for every n ≥ 5: f(4, n) = 4n − 7, including counts that are not prime powers such as 15 and 21 ([PROOF.md](PROOF.md#8-length-4-for-odd-n), Section 8).

![Where the exact maximum is now known](figures/status.png)

**How fast the maximum grows.** Alon and Lubetzky, who introduced the problem in 2007, asked for the exact growth rate x(n) = lim f(ℓ, n)/ℓ as ℓ grows. It is now known except for odd n that are not prime powers:

| n | growth rate x(n) | why |
|---|---|---|
| even | n − 2 | the table above |
| an odd prime power: 3, 5, 7, 9, 11, 13, 17, … | n − 1 | simplex codes reach the upper bound ℓ(n − 1) + 1 exactly |
| any other odd n: 15, 21, 33, 35, 39, … | more than n − 2, at most n − 1 | stacking simplex codes, for example 13.2 ≤ x(15) ≤ 14 |

Along the way: if q is an odd prime power, then f(ℓ, q) = q^k exactly at the lengths ℓ = (q^k − 1)/(q − 1), for example f(31, 5) = 125 and f(57, 7) = 343. For the other odd n there are new record collections, such as 4489 strings of length 340 over 15 symbols, where the earlier construction gave 4421.

![What is known about the growth rate](figures/growth.png)

**This is not a complete answer.** The light grey and yellow cells in the first figure and the orange bars in the second are still open. For small odd n the formula in the first table can fail: f(8, 7) = 49, while ℓ(n − 2) + 1 would be 41.

*Written by Claude (Anthropic's AI model) in a session with the owner of this repository. "I" below means Claude.*

## What has been checked, and how

| Part | Lean proof checker | Written proof |
|---|---|---|
| All results for multiples of 4 | yes | [PROOF.md](PROOF.md), Sections 1 to 3 |
| The result for ℓ mod 4 = 1 and every even n | yes | Sections 1 and 2 |
| The results for large n | **no** | Section 4 |
| The upper bound ℓ(n − 1) + 1 for every n | yes | Section 7.1 |
| Simplex codes: exact values and growth rate for odd primes | yes | Section 7.2 |
| The same for odd prime powers that are not primes (9, 25, 27, …) | **no**, computer check for 9, 25 and 27 | Section 7.2 |
| Stacking, and the bounds for the other odd n | yes, for every row of the table in Section 7.4 | Sections 7.3 and 7.4 |
| Length 4 for odd n | yes | Section 8 |
| Even n: the bound ℓ(n − 2) + 1 for even ℓ, and ℓ(n − 2) − 1 for ℓ ≡ 2 when n ≥ 8 is a multiple of 4 | yes | Sections 9.1 and 9.2 |
| Even n: n = 6, 10, 14, … from length L(n) on | yes when q in Section 9.3 is a prime; computer check of the planes for q = 9 and 25 | Section 9.3 |
| Even n: what a collection reaching ℓ(n − 2) + 1 must look like | **no**, tested on 27 examples | Section 10 |
| Length 6: f(6, n) = 6(n − 2) − 1 for n = 10, 14, 18, … | yes, except the finite step (Lemma 10), which the Lean proof takes as a hypothesis; that step is an exhaustive search, repeated with a SAT solver | Section 11 |
| Odd ℓ, even n: the maximum is never ℓ(n − 2) + 1 | yes | Section 12.1 |

No mathematician has reviewed any of this yet. Section 4 and Lemma 10 in Section 11 deserve the closest look, because only I have checked them.

```sh
cd lean && lake build       # checks the ten Lean files, about two minutes (needs Lean, no extra library)
python3 verify.py           # checks the finite claims, takes one to two minutes
python3 verify.py show 5 6  # prints a largest collection for length 5 over 6 symbols
gcc -O3 -o mc search/mc.c && ./mc 5 5   # complete search: f(5, 5) = 17, about two minutes
./mc 4 5                    # complete search: f(4, 5) = 13, instant
pip install pycryptosat     # for the next two lines
python3 search/length6/families.py   # the finite step of Section 11 again, with a SAT solver, one to two minutes
python3 search/length6/pipeline.py 10 900 3600 0 1   # separate check that f(6, 10) < 49 (194 cases), about an hour
```

To trust the Lean part you only need to read the short definitions at the top of [lean/XorPower.lean](lean/XorPower.lean), the two extra definitions `IsPrime` and `len` at the top of [lean/Odd.lean](lean/Odd.lean), and the results at the bottom of each file. The length-4 result, `length_four` at the bottom of [lean/Length4.lean](lean/Length4.lean), uses only the definitions in `XorPower.lean`. So do the results for even n at the bottom of [lean/Even.lean](lean/Even.lean): `upper_even_length`, `multiple_of_four`, `two_mod_four` (which also uses `IsPrime`) and `six_symbols`. The length-6 result, `theorem6_of_L10` at the bottom of [lean/SixE.lean](lean/SixE.lean), assumes `L10`, the three facts of Lemma 10, defined in [lean/SixD.lean](lean/SixD.lean) with its third part `L10c` in [lean/SixC.lean](lean/SixC.lean); these use `freq`, `numF` and `cnt2`, which count strings with given symbols at given places. Theorem 7, `extend_middle` at the bottom of [lean/Seven.lean](lean/Seven.lean), and its consequences `three_mod_four` and `seven_ten` (f(7, 10) is 56 or 58) use only the definitions in `XorPower.lean`.

## The idea

**Building large collections.** There is a collection of 4(n − 2) + 1 strings of length 4 with a useful partner: the string 1111 differs from each of them in an *even* number of places. That lets you extend any collection from length ℓ to length ℓ + 4 and gain exactly 4(n − 2) strings. So a few short starting collections are enough for all lengths.

**Showing that nothing is larger.** Turn every string into a vector of ℓn bits and look at the differences to one fixed string. The condition "odd number of places" becomes a condition on these vectors that forces them to be independent, which bounds their number. When n is a multiple of 4, adding up all vectors with plus and minus signs in two different ways gives two numbers that agree only if ℓ mod 4 is 0 or 1. That settles the correction term.

**Large n.** With many symbols, some of them must behave exactly alike. Comparing two such symbols produces 2ℓ − 2 extra independent directions that the strings cannot use.

**Odd prime powers.** If q is a prime power, the simplex code takes every linear function on the k-dimensional space over the field with q elements and writes down its values at one point of every line through the origin. Two different functions agree exactly on a hyperplane, so their strings differ in q^(k−1) places, an odd number. That gives q^k strings of length (q^k − 1)/(q − 1), which is exactly the upper bound.

**Stacking.** A collection of Q strings of length c over n symbols can serve as an alphabet: take any collection over Q symbols and replace each symbol by its string. An odd number of positions, each contributing an odd number of differences, still gives an odd total. For 15 symbols, the 67 strings of length 5 from the construction above become the letters of the simplex codes over 67 symbols. The ratio of strings to length then tends to 66/5 = 13.2.

**Length 4.** Call two strings at distance 1 a *line*. The construction above has lines in every direction. A line in direction i lets you write a new symbol at place i and still have an odd collection, and these extra strings give vectors that the collection cannot use. Lines in k directions lower the upper bound by k, or by k − 1 if k is odd. With lines in every direction, that is exactly the gap between the construction and the old upper bound for lengths 0 and 1 mod 4. At length 4, a short count shows that a collection without lines in some direction is small.

**Even n, the rest.** Two facts pull against each other. Counting agreements with one string b shows that, at even length and with an even number of strings, some place has b's symbol an even number of times. On the other hand, in a collection one string short of the bound (or, for multiples of 4, three short), every symbol must occur an odd number of times. Otherwise the pairs of symbols at that place give new vectors with product 1 with each other and 0 with the strings, and there is no room for them. That gives the bound ℓ(n − 2) + 1 at even length, and ℓ(n − 2) − 1 at length 2 mod 4 when n is a multiple of 4. For n = 6, 10, 14, … the bound is reached: take a projective plane over n − 1 symbols and leave the n-th symbol unused. The unused symbol written everywhere is at even distance from every string, so the plane can be glued onto shorter collections like the gadget, and that gives every longer length.

**The shape of a largest collection.** For even n and even ℓ, a collection reaching ℓ(n − 2) + 1 always has a partner: at every place exactly one symbol occurs an even number of times, and the string of these symbols is at even distance from all the others. Calling it 0…0, for any two places u ≠ v and nonzero symbols a, b, the number of strings with x_u ∈ {0, a} and x_v ∈ {0, b} is odd. Much follows from this rule: every direction holds at most one line; if some place never shows 0, then ℓ ≥ n, which is why the planes cannot be shorter than n; and at lengths 2 mod 4 some direction has no line at all. On its own it does not decide any of the open lengths.

**Length 6.** Suppose there were 6(n − 2) strings over n = 10, 14, 18, … symbols, one more than the construction gives. If every place had a symbol that is used just once, you could add two new symbols at every place and get 12 more strings, which is more than the bound for the multiple of 4 above n allows. So at some place no symbol is used just once. Sort the strings by their symbol at that place. On average a symbol has fewer than six strings, and the parity rules make small groups of strings look alike. A computer search over these groups shows that groups of five or seven hardly fit next to each other. So many symbols are used exactly three times, and their groups of three fit together in only one way. Each of these groups comes with extra strings, usually one, and together they form a block that can be copied just like a symbol that is used once. So the same trick can be used again, and it leads to a second place where no symbol is used just once. The two places contradict each other.

## How I got here, including what failed

1. **Four symbols first.** I started with n = 4 ([OEIS A128037](https://oeis.org/A128037)) and had a proof. Then I found that a 2023 paper on quadratic forms already covers that case in different language, so I dropped it as a result of its own.
2. **A formula that was too good.** I then expected ℓ(n − 2) to be reached for ℓ mod 4 = 2 as well. A computer search for the missing building block of length 6 kept stopping one short. I then found an algebraic reason why blocks of that kind cannot reach it, so the claim became "one of two values".
3. **A proof with a hole.** My first argument for large n assumed that every column has symbols used only once. I could not justify that, so I replaced it by the argument in Section 4, which does not need it. The price is that it settles only ℓ mod 4 = 0 and 1.
4. **Building blocks for 5 and 7 symbols.** For odd n I first tried to repeat the length-4 trick with a block that loses nothing against the upper bound. Computer searches over symmetric blocks (lengths 7 and 9 for 5 symbols, length 9 for 7 symbols) found none. I then showed that such a block needs odd length and a rigid structure. A general local search did worse still: it could not even reproduce the known values for 5 symbols.
5. **The planes were a special case.** Alon and Lubetzky used affine planes, and Füredi, Imolay and Schweitzer projective planes. Both are dimension 2. In higher dimensions the same idea (simplex codes) closes the gap completely for odd prime powers. Before posting I looked for this in both papers, in Lubetzky's thesis, in the Left to Solve catalogue and on GitHub, and did not find it.
6. **Stacking for the other odd n.** No simplex code has 15 symbols. Stacking gives 13.2, the first improvement over 13. I could not reach 14. The bound is limited by the best short collections, and I found no short collections better than those of part (a).
7. **Why I stopped short of 15 symbols.** Beating 13.2 needs collections over 15 symbols of length 16 or more that beat part (a). At length 16 the best possible one exists exactly when a projective plane of order 15 does, which nobody knows. Merging two of the 16 symbols in the simplex codes over the field with 16 elements does not help either: for dimension 3 or more, an odd collection inside such a code has at most half of its strings. So I turned to short lengths, where I could prove something: length 4 is settled for every odd n (Section 8). The same method does not settle length 5, because a collection of length 5 over 5 symbols can have 16 strings without a single line.
8. **Checking length 4 in Lean.** The first version of Section 8 had only a written proof. While writing the Lean proof I found a shorter count for collections without lines in some direction, but it gave only 3n strings, so n = 5 still rested on the computer searches. Counting the symbols of one line as well gives 3n − 2, and Lean now covers every odd n ≥ 5.
9. **Finishing even n.** The owner of this repository asked whether there is a formula for all values. For odd n none is in reach, because at length n + 1 it would decide whether projective planes of order n exist. For even n I first looked for a building block of length 7 over 6 symbols that could be used like the gadget. Local searches stalled, and exhaustive searches over symmetric candidates found none. While testing the linear algebra on actual collections, I noticed that in the larger ones every symbol occurred an odd number of times. Turning that into a proof gave the two upper bounds of Section 9. The constructions for n = 6, 10, 14, … came from a search over 6 symbols that returned 25 strings of length 6, where I expected at most 23: a projective plane over 5 symbols with the sixth symbol unused.
10. **Length 6 over 10 symbols, first attempt.** Next I tried to decide whether 47, 48 or 49 strings is right there. SAT searches for 49 strings ran without finishing, so I turned to structure. Testing the linear algebra on every known largest collection led to the partner and the parity rule of Section 10, and from those to the facts about lines and about places that never show the partner symbol. These rule out the simplest shapes a set of 49 strings could have. A SAT solver then found, over 6 symbols, a largest collection whose line-free directions all use the partner symbol, the kind of direction these facts leave open, so they cannot settle the question on their own.
11. **Ruling out 49.** The owner of this repository asked me to work through the cases. A SAT model of whole cases ran for an hour on the two most constrained ones without an answer. Fixing the place types did not help at first. Two changes did: renaming symbols so that each place's odd symbols are 1, …, B (this removed most of the symmetry), and testing the classes other than the partner's on their own, which takes seconds. A complete run on 6 symbols, where collections of 25 strings exist, keeps the patterns of the known ones, which is the main evidence that the programs do not rule out too much. The result was f(6, 10) ≤ 48. The programs are still here ([search/length6](search/length6/README.md)), but the next item made them unnecessary.
12. **Length 6 for every even n.** I expected that deciding between 47 and 48 would take another large search, and I prepared one: a collection of 48 strings has a place of a special kind, which can look in only 427 ways. A SAT solver ruled out 401 of them in less than a minute each and got stuck on the last 26, all from one family. Looking at that family from a place where no symbol is used just once, I saw that many symbols there would be used exactly three times. When I listed the ways in which such groups of three can fit together, there was essentially only one. From there the rest could be done by hand, and nothing in it needed n to be 10. The 427 patterns are not part of the proof, so that code is not included.

## Earlier work

- N. Alon and E. Lubetzky, [Codes and Xor graph products](https://www.cs.tau.ac.il/~nogaa/PDFS/xor4.pdf), *Combinatorica* 27 (2007), 13–33. They introduced the problem and asked for the growth rate (Question 4.3). Their Lemma 3.6 uses affine planes to show q − 1 − q/(q + 2) ≤ x(q) ≤ q − 1 for odd prime powers q. The same question is Question 5.4.3 in E. Lubetzky's [PhD thesis](https://courant.nyu.edu/~eyal/papers/phd.pdf) (2007).
- Z. Füredi, A. Imolay and Á. Schweitzer, [Clique number of xor-powers of Kneser graphs](https://doi.org/10.37236/14969), *Electronic Journal of Combinatorics* 33(2) (2026), P2.47. The bounds above, and exact values such as f(8, 7) = 49 from projective planes. In their language, f(ℓ, n) is the clique number of the ℓ-th xor-power of the complete graph on n vertices.
- N. Lorenz and M. C. Zimmermann, [Cliques in representation graphs of quadratic forms](https://arxiv.org/abs/2306.07108) (2023). For n = 4 the problem is a case of their Theorem A. See the remark in [PROOF.md](PROOF.md#6-earlier-work-on-four-symbols).
- B. Dobbelaere computed f(6, 4) and f(7, 4) in 2019 ([OEIS A128037](https://oeis.org/A128037)).
- L. Eriksson, [kneser-xor-power-cliques](https://github.com/lluiseriksson/kneser-xor-power-cliques) (GitHub, December 4, 2026). It contains a Lean proof of the upper bound ℓn − ℓ + 1 and exact values for a few small cases. It also has collections of sizes 3n − 6, 4n − 7, 6n − 13, 7n − 14 and 8n − 15 for ℓ = 3, 4, 6, 7, 8, the same sizes as part (a) in [PROOF.md](PROOF.md); for ℓ = 5 it gives 5n − 10, two less. It shows that for ℓ ≡ 2 (mod 4) one family of constructions cannot reach ℓ(n − 2). It has no upper bound below ℓn − ℓ + 1, so it does not determine f(ℓ, n). For three symbols it notes that the code {(a, b, a + b, a + 2b)} reaches the upper bound at length 4, which is the simplex code with k = 2. I found this repository only after posting the first version of this one.
- For n = 3 the exact values are also known. [TenLights-Nanxiao](https://github.com/TenLights-Nanxiao/A128036-odd-distance) posted a proof in December 2026 of a formula conjectured by F. J. Muñoz ([OEIS A128036](https://oeis.org/A128036)). It gives x(3) = 2, and it uses the ternary simplex code of length 13.
- Simplex codes are classical; see the [Error Correction Zoo](https://errorcorrectionzoo.org/c/q-ary_simplex). All their distances are equal.

On December 27, 2026 I searched the web, arXiv, GitHub and the OEIS and found no earlier proof of the results in the first table. On December 28 I searched again for the length-4 result and found only the matching construction (in part (a), and in Eriksson's repository), not the upper bound. A last search before adding its Lean proof found nothing new. On December 28 I also searched for the results of Section 9 (the bounds for even n and the planes with a spare symbol) on the web and GitHub and found nothing. Füredi, Imolay and Schweitzer use projective planes for odd n; leaving one symbol unused gives the value at length n for even n, but I found no upper bound or extension to longer lengths. That search missed Eriksson's repository above, whose constructions match part (a) for several lengths; the exact values still need the upper bounds proved here. Later that day I repeated the search for the results on odd n: the growth rate n − 1 for odd prime powers, and the stacking bound. I checked the papers above, Lubetzky's thesis, the Left to Solve catalogue, GitHub, arXiv and the OEIS, and found neither. One could still exist under a different name. A search on December 28 for computations of f(6, 10) found none; Eriksson's repository has a collection of 47 strings there, as in part (a), but no upper bound below the general one. A search the same day for the results of Section 10 (partners and the parity rule for largest collections) also found nothing. On December 29 I searched the web and GitHub again for exact values at length 6, and for the extension result of Section 12.1, and found only the papers above and this repository; Eriksson's repository had not changed.
