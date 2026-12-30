import Six

/-!
# Odd length: the middle value never occurs (Theorem 7 of `PROOF.md`, Section 12.1)

Let `n ≥ 4` be even and `l` odd. Every collection of `l(n-2) + 1` strings with all distances odd
can be extended by one more string (`extend_middle`). So the maximum is never `l(n-2) + 1`
(`not_middle`), and for `l ≡ 3 (mod 4)` it is `l(n-2)` or `l(n-2) + 2` (`three_mod_four`). For
example `f(7, 10)` is 56 or 58 (`seven_ten`).

The proof: at every place exactly one symbol occurs an even number of times (two such symbols
would give two vectors that do not fit next to the strings, `two_families`), and the string `w`
of these symbols is at odd distance from every string, by adding up the frequencies.
-/

set_option linter.unusedSimpArgs false

namespace XorPower

theorem OddSet.perm {n l : Nat} {S T : List Str} (h : OddSet n l S) (p : S.Perm T) :
    OddSet n l T :=
  ⟨fun u hu => h.1 u (p.mem_iff.2 hu),
    (p.pairwise_iff (R := fun u v => dist u v % 2 = 1) (fun {a b} e => by rwa [dist_comm])).1 h.2⟩

theorem freq_perm {S T : List Str} (p : S.Perm T) (i c : Nat) : freq S i c = freq T i c :=
  p.countP_eq _

theorem sumTo_mod2 (f g : Nat → Nat) : ∀ k, (∀ j, j < k → f j % 2 = g j % 2) →
    sumTo f k % 2 = sumTo g k % 2
  | 0, _ => rfl
  | k + 1, h => by
    have := sumTo_mod2 f g k (fun j hj => h j (by omega))
    have := h k (by omega)
    simp only [sumTo]; omega

theorem sumTo_even (f : Nat → Nat) : ∀ k, (∀ j, j < k → f j % 2 = 0) → sumTo f k % 2 = 0
  | 0, _ => rfl
  | k + 1, h => by
    have := sumTo_even f k (fun j hj => h j (by omega))
    have := h k (by omega)
    simp only [sumTo]; omega

theorem sumTo_ones (k : Nat) : sumTo (fun _ => 1) k = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [sumTo, ih]

/-- Choosing a symbol for every place gives a string. -/
theorem choose_str (n : Nat) : ∀ (l : Nat) (P : Nat → Nat → Prop),
    (∀ i, i < l → ∃ c, c < n ∧ P i c) →
    ∃ w : Str, w.length = l ∧ (∀ a ∈ w, a < n) ∧ ∀ i, i < l → P i (sym w i)
  | 0, _, _ => ⟨[], rfl, by simp, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | l + 1, P, hP => by
    obtain ⟨c, hc, hPc⟩ := hP 0 (by omega)
    obtain ⟨w, hwl, hwn, hw⟩ := choose_str n l (fun i d => P (i + 1) d)
      (fun i hi => hP (i + 1) (by omega))
    refine ⟨c :: w, by simp [hwl], ?_, ?_⟩
    · intro a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact hc
      · exact hwn a ha
    · intro i hi
      cases i with
      | zero => exact hPc
      | succ i => rw [sym_cons_succ]; exact hw i (by omega)

/-- For odd length: if every string of `S` is at odd distance from `b`, the frequencies of `b`'s
symbols add up to an even number. -/
theorem freq_sum_odd {l : Nat} (hl : l % 2 = 1) (b : Str) (hb : b.length = l) : ∀ (S : List Str),
    (∀ x ∈ S, x.length = l ∧ dist x b % 2 = 1) →
    sumTo (fun i => freq S i (sym b i)) l % 2 = 0
  | [], _ => by rw [sumTo_zero (fun i => freq [] i (sym b i)) l (fun _ _ => rfl)]
  | x :: S, h => by
    have ih := freq_sum_odd hl b hb S (fun y hy => h y (by simp [hy]))
    obtain ⟨hx, hd⟩ := h x (by simp)
    have e1 := sumTo_add (fun i => freq S i (sym b i))
      (fun i => if sym x i = sym b i then 1 else 0) l
    have e2 := dist_sumTo x b (by omega)
    have e3 := sumTo_compl (fun p => if sym x p = sym b p then 0 else 1) l (fun j _ => by
      split <;> omega)
    have e4 : sumTo (fun p => 1 - if sym x p = sym b p then 0 else 1) l =
        sumTo (fun i => if sym x i = sym b i then 1 else 0) l :=
      sumTo_congr l (fun j _ => by split <;> rfl)
    rw [hx] at e2
    have e5 : sumTo (fun i => freq (x :: S) i (sym b i)) l =
        sumTo (fun i => freq S i (sym b i) + if sym x i = sym b i then 1 else 0) l :=
      sumTo_congr l (fun j _ => freq_cons x S j (sym b j))
    rw [e5, e1]
    omega

/-- For odd length, the frequencies of the symbols of a member of `S` add up to an odd number. -/
theorem freq_sum_member {n l : Nat} (hl : l % 2 = 1) {S : List Str} (h : OddSet n l S) {x : Str}
    (hx : x ∈ S) : sumTo (fun i => freq S i (sym x i)) l % 2 = 1 := by
  have p := List.perm_cons_erase hx
  have h' := h.perm p
  have hxl := (h.1 x hx).1
  have e1 : sumTo (fun i => freq S i (sym x i)) l =
      sumTo (fun i => freq (S.erase x) i (sym x i) + 1) l :=
    sumTo_congr l (fun j _ => by rw [freq_perm p, freq_cons, ite_eq_left rfl])
  have e2 := sumTo_add (fun i => freq (S.erase x) i (sym x i)) (fun _ => 1) l
  have e3 := freq_sum_odd hl x hxl (S.erase x) (fun y hy => by
    obtain ⟨hyl, _, hd⟩ := member h' hy
    exact ⟨hyl, hd⟩)
  rw [e1, e2, sumTo_ones]
  omega

/-- If the symbol of `b` occurs an odd number of times at place `i`, no two other symbols can both
occur an even number of times there (with `l(n-2) + 1` strings in all). -/
theorem even_unique {n l : Nat} (hn : n % 2 = 0) (h4 : 4 ≤ n) {b : Str} {S : List Str}
    (h : OddSet n l (b :: S)) (hS : S.length = l * (n - 2)) {i : Nat} (hi : i < l)
    (hb : freq (b :: S) i (sym b i) % 2 = 1) {c₁ c₂ : Nat} (hc₁ : c₁ < n) (hc₂ : c₂ < n)
    (h12 : c₁ ≠ c₂) (e₁ : freq (b :: S) i c₁ % 2 = 0) (e₂ : freq (b :: S) i c₂ % 2 = 0) :
    False := by
  have hA := anti_of_oddSet h
  have hev := even_mul l n hn
  have n1 : c₁ ≠ sym b i := fun e => by rw [e] at e₁; omega
  have n2 : c₂ ≠ sym b i := fun e => by rw [e] at e₂; omega
  have fb : freq S i (sym b i) % 2 = 0 := by
    have := freq_cons b S i (sym b i)
    rw [ite_eq_left rfl] at this; omega
  have f1 : freq S i c₁ % 2 = 0 := by
    have := freq_cons b S i c₁
    rw [ite_eq_right (fun e => n1 e.symm)] at this; omega
  have f2 : freq S i c₂ % 2 = 0 := by
    have := freq_cons b S i c₂
    rw [ite_eq_right (fun e => n2 e.symm)] at this; omega
  have o1 : S.countP (off b i c₁) % 2 = 0 := by have := count_off b n1 S; omega
  have o2 : S.countP (off b i c₂) % 2 = 0 := by have := count_off b n2 S; omega
  have := two_families n l hn (by omega) (S.map (enc n b))
    [shifted n l b S i c₁ (off b i c₁), shifted n l b S i c₂ (off b i c₂)]
    (fun v hv => (hA.1 v hv).1)
    (fun v hv => by
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact shifted_good h hc₁ _
      · exact shifted_good h hc₂ _)
    hA.2
    (List.pairwise_pair.2 (t_pair h hi hc₁ hc₂ n1 n2 h12 o2 f1))
    (fun u hu v hv => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hu
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact t_orth h hi hc₁ n1 o1 hx
      · exact t_orth h hi hc₂ n2 o2 hx)
    (by simp; omega) (by simp)
  simp at this; omega

/-- **Theorem 7.** For even `n ≥ 4` and odd `l`, every collection of `l(n-2) + 1` strings with
all distances odd can be extended by one string. -/
theorem extend_middle {n l : Nat} (hn : n % 2 = 0) (h4 : 4 ≤ n) (hl : l % 2 = 1) {S : List Str}
    (h : OddSet n l S) (hS : S.length = l * (n - 2) + 1) : ∃ w, OddSet n l (w :: S) := by
  have hev := even_mul l n hn
  have hsym : ∀ i, i < l → ∀ x ∈ S, sym x i < n := fun i hi x hx =>
    sym_lt (h.1 x hx).2 (by rw [(h.1 x hx).1]; exact hi)
  -- at every place some symbol occurs an even number of times
  have hex : ∀ i, i < l → ∃ c, c < n ∧ freq S i c % 2 = 0 := by
    intro i hi
    apply Classical.byContradiction
    intro hno
    have hodd : ∀ c, c < n → freq S i c % 2 = 1 := fun c hc =>
      Nat.mod_two_ne_zero.1 fun e => hno ⟨c, hc, e⟩
    have e1 : sumTo (fun c => freq S i c) n % 2 = n % 2 := sumTo_odd _ n hodd
    have e2 : sumTo (fun c => freq S i c) n = S.length := sumTo_freq i n S (hsym i hi)
    omega
  -- and some symbol an odd number of times
  have hodd : ∀ i, i < l → ∃ c, c < n ∧ freq S i c % 2 = 1 := by
    intro i hi
    apply Classical.byContradiction
    intro hno
    have hall : ∀ c, c < n → freq S i c % 2 = 0 := fun c hc =>
      Nat.mod_two_ne_one.1 fun e => hno ⟨c, hc, e⟩
    have e1 : sumTo (fun c => freq S i c) n % 2 = 0 := sumTo_even _ n hall
    have e2 : sumTo (fun c => freq S i c) n = S.length := sumTo_freq i n S (hsym i hi)
    omega
  -- the even one is unique
  have huniq : ∀ i, i < l → ∀ c₁ c₂, c₁ < n → c₂ < n → freq S i c₁ % 2 = 0 →
      freq S i c₂ % 2 = 0 → c₁ = c₂ := by
    intro i hi c₁ c₂ hc₁ hc₂ e₁ e₂
    apply Classical.byContradiction
    intro hne
    obtain ⟨c, hc, ho⟩ := hodd i hi
    obtain ⟨b, hbS, hbc⟩ : ∃ b ∈ S, (sym b i == c) = true :=
      List.countP_pos_iff.1 (by unfold freq at ho; omega)
    have hbc' : sym b i = c := by simpa using hbc
    have p := List.perm_cons_erase hbS
    have h' := h.perm p
    have hlen : (S.erase b).length = l * (n - 2) := by
      rw [List.length_erase_of_mem hbS]; omega
    exact even_unique hn h4 h' hlen hi (by rw [← freq_perm p, hbc']; exact ho) hc₁ hc₂ hne
      (by rw [← freq_perm p]; exact e₁) (by rw [← freq_perm p]; exact e₂)
  obtain ⟨w, hwl, hwn, hw⟩ := choose_str n l (fun i c => freq S i c % 2 = 0) hex
  refine ⟨w, fun u hu => ?_, List.pairwise_cons.2 ⟨fun x hx => ?_, h.2⟩⟩
  · rcases List.mem_cons.1 hu with rfl | hu
    · exact ⟨hwl, hwn⟩
    · exact h.1 u hu
  · have hxl := (h.1 x hx).1
    have e1 := freq_sum_member hl h hx
    have e2 : sumTo (fun i => freq S i (sym x i)) l % 2 =
        sumTo (fun p => if sym w p = sym x p then 0 else 1) l % 2 := by
      apply sumTo_mod2
      intro j hj
      by_cases e : sym w j = sym x j
      · rw [ite_eq_left e, ← e]; exact hw j hj
      · rw [ite_eq_right e]
        rcases Nat.mod_two_eq_zero_or_one (freq S j (sym x j)) with z | z
        · exact absurd (huniq j hj _ _ (hsym j hj x hx)
            (sym_lt hwn (by rw [hwl]; exact hj)) z (hw j hj)) (fun t => e t.symm)
        · exact z
    have e3 := dist_sumTo w x (by rw [hxl, hwl])
    rw [hwl] at e3
    omega

/-- So for odd `l` and even `n ≥ 4` the maximum is never `l(n-2) + 1`. -/
theorem not_middle {n l : Nat} (hn : n % 2 = 0) (h4 : 4 ≤ n) (hl : l % 2 = 1) :
    ¬ Largest n l (l * (n - 2) + 1) := by
  intro hL
  obtain ⟨⟨S, hS, hm⟩, hmax⟩ := hL
  obtain ⟨w, hw⟩ := extend_middle hn h4 hl hS hm
  have := hmax _ hw
  simp only [List.length_cons] at this
  omega

/-- For `l = 3, 7, 11, ...` and even `n ≥ 4` the maximum is `l(n-2)` or `l(n-2) + 2`. -/
theorem three_mod_four {n l m : Nat} (hn : n % 2 = 0) (h4 : 4 ≤ n) (hl : l % 4 = 3)
    (hL : Largest n l m) : m = l * (n - 2) ∨ m = l * (n - 2) + 2 := by
  obtain ⟨T, hT, hTl⟩ := lower n l (by omega) (by omega)
  rw [show extra l = 0 from by unfold extra; split <;> (try split) <;> omega] at hTl
  obtain ⟨⟨S, hS, hm⟩, hmax⟩ := hL
  have h1 := hmax T hT
  have h2 := upper_even n l hn (by omega) S hS
  have h3 : m ≠ l * (n - 2) + 1 := by
    intro e
    exact not_middle hn h4 (by omega) ⟨⟨S, hS, by omega⟩, fun U hU => e ▸ hmax U hU⟩
  omega

/-- `f(7, 10)` is 56 or 58. -/
theorem seven_ten {m : Nat} (hL : Largest 10 7 m) : m = 56 ∨ m = 58 :=
  three_mod_four (by decide) (by decide) (by decide) hL

end XorPower

#print axioms XorPower.extend_middle
#print axioms XorPower.three_mod_four
#print axioms XorPower.seven_ten
