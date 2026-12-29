# Programs for length 6

- `families.py` checks Lemma 10 of [PROOF.md](../../PROOF.md) (Section 11.3) with a SAT solver. The proof itself uses the exhaustive search in [verify.py](../../verify.py); this is a second, independent check.
- All other files belong to an older computer search. It shows that there are no 49 strings of length 6 over 10 symbols with all distances odd, so f(6, 10) ≤ 48. Theorem 6 in PROOF.md now gives f(6, 10) = 47 with a much shorter argument. The older search is kept because it is independent of that proof: it rests on Theorem 5 (Section 10), not on Section 11.

The rest of this file describes the older search. S is a collection of 49 strings, and (a) to (f) are the parts of Theorem 5.

## 1. Classes at a line-free place

Rename the symbols at each place so that the partner of Theorem 5 (a) is 000000. Then every string has an even number of nonzero places, and at every place 0 occurs an even number of times and every other symbol an odd number of times. By Theorem 5 (f) some direction has no line. Move that place to the front and call it place 0. For a symbol a, the *class* C_a is the set of strings with a at place 0. Write m₀ = |C_0| and s_a = |C_a|.

On the other five places, two strings of the same class have odd distance, and two strings of different classes have even distance, which is not 0 because place 0 has no line. A string of C_a with a ≠ 0 has an even number of zeros among these five places, and a string of C_0 has an odd number.

**The counts at place 0.** m₀ is even and at least 2 by (e). The s_a with a ≠ 0 are odd and congruent modulo 4 by (c). At most one of them is 1: two classes {y} and {y′} would have, by Lemma 7, equal sets {y_j} = {y′_j} at every place j ≠ 0, so y and y′ would differ only at place 0.

**Types.** Fix one of the five other places, v. Let o be the parity of the number of strings in C_0 with 0 at v, and let σ be the set of nonzero symbols that occur in C_0 at v a number of times with the same parity as o. Put B = |σ|; it is odd, and o + (number of symbols with an odd count in C_0 at v) ≤ m₀. By (b), for a ≠ 0 and c ≠ 0 the numbers of strings of C_a with 0 at v and with c at v add up to 1 + (number in C_0 with 0) + (number in C_0 with c), modulo 2. So the symbols that occur an odd number of times at v among the strings of C_a are exactly those of σ if C_a has an even number of zeros at v, and exactly the 10 − B symbols outside σ (including 0) if it has an odd number. Call B the *type* of v. Each of these symbols needs a string of C_a, so s_a ≥ B or s_a ≥ 10 − B accordingly.

Three parity facts restrict the choices. Each class C_a with a ≠ 0 has an odd number of zeros at an even number of the five places, because its strings have an even number of zeros there. For the same reason applied to C_0, which has even size, o is 1 at an even number of places. A class of three strings has three different symbols at an odd number of places: its three distances are odd, and a place showing at most two different symbols separates an even number of its three pairs.

**The cases.** Minimizing over these choices (the values of o and B at the five places, and for each class the places where it has an odd number of zeros) gives s_a ≥ 7, 5, 3 for m₀ = 2, 4, 6, and nothing beyond s_a ≥ 1 for larger m₀. Together with s_1 + … + s_9 = 49 − m₀ this leaves 14 possibilities for (m₀; s_1, …, s_9), with s_1 ≥ … ≥ s_9:

(4; 5⁹), (6; 19, 3⁸), (6; 15, 7, 3⁷), (6; 11, 11, 3⁷), (6; 11, 7, 7, 3⁶), (6; 7⁴, 3⁵), (8; 5⁸, 1), (10; 15, 3⁸), (10; 11, 7, 3⁷), (10; 7³, 3⁶), (14; 11, 3⁸), (14; 7², 3⁷), (18; 7, 3⁸), (22; 3⁹).

For each case the same conditions allow only some multisets of types for the five places: 38 for (4; 5⁹), 11 for each case with m₀ = 6, 3 for (8; 5⁸, 1) and 14 for each of the other seven, 194 in all. Within one of these, order the five places by type and rename the nonzero symbols at each place v so that σ = {1, …, B_v}.

## 2. The search

For each of the 194 pairs (case, types), a SAT solver first looks for the classes C_1, …, C_9 alone, as strings on the five places other than 0, with these conditions: odd distances inside a class and even nonzero distances across classes, an even number of zeros in each string, and in each class at each place v odd counts exactly on {1, …, B_v} or exactly on its complement. This has no solution for 187 of the 194 pairs.

The other seven pairs are the types {1, 1, 1, 1, 3} in case (6; 19, 3⁸); {1, 1, 1, 1, 3}, {1, 1, 1, 7, 9} and {1, 7, 9, 9, 9} in case (10; 15, 3⁸); and {1, 1, 1, 1, 3}, {1, 1, 1, 7, 9} and {3, 9, 9, 9, 9} in case (22; 3⁹). For these, the full model adds C_0 and these facts at the five other places: the frequency parities of (a), the pair rule (b) for every pair of places, the mod 4 law (c), (e), the lower bounds on class sizes from part 1 (which hold at every place, not only at place 0), and, from (d) and Lemma A, that each direction has lines in at most one class and then all its nonzero symbols occur 1 modulo 4 times. It has no solution either.

Both models break symmetry only by orderings that every solution can be brought into: the strings inside a class, classes of equal size, places of equal type, and the symbols inside {1, …, B_v} and outside it. All of these are lex-leader conditions for one fixed order, so they can be imposed together.

## 3. Checking

- **Two solvers.** CryptoMiniSat 5.20, which works with parity constraints directly, settled all 194 pairs, in 39 minutes in all and at most 9 minutes for one. CaDiCaL 3.1.1 settled them again from a translation into plain clauses (186 pairs with the class-only model, 8 with the full model) and wrote a DRAT proof of each answer, of up to 1.5 GB. drat-trim checked all 194 proofs. CaDiCaL took 39 minutes in all and drat-trim 17. The answers and times for every pair are in [`results.json`](results.json).
- **Six symbols, where the answer is known.** Run with n = 6 (and m₀ = 0 allowed, since there ℓ = n), the same programs leave three pairs, among them the patterns of the known collections of 25 strings (the plane, and the collection of Section 10.5), and the full model finds a valid collection for each of the three. The full model also accepts every known collection of 25 strings in normal form.
- **What has to be trusted.** Theorem 5 (whose proof is written out but not checked by Lean), the case split of part 1, which [`verify.py`](../../verify.py) recomputes, and the translation of the conditions into the solver's input.

```sh
pip install pycryptosat
python3 search/length6/placetypes.py 10                                   # lists the 194 pairs
python3 search/length6/pipeline.py 10 900 3600 0 1                        # all of them, about an hour
python3 search/length6/certify.py 22,3,3,3,3,3,3,3,3,3 1,1,1,1,3 full     # one pair with CaDiCaL, proof checked by drat-trim
```
