import Length4

/-!
# Even numbers of symbols: the remaining cases

This file proves Theorem 4 of `PROOF.md` (Section 9). Let `n ≥ 4` be even.

* `upper_even_length`: for even `l`, at most `l(n-2) + 1` strings. With the construction of part
  (a), `length_zero_mod_four` gives the exact value `l(n-2) + 1` for every `l ≡ 0 (mod 4)`.
* `upper_four_two`: if `n ≥ 8` is a multiple of 4 and `l ≡ 2 (mod 4)`, at most `l(n-2) - 1`.
  `multiple_of_four` then gives the exact value at every length except 2.
* `two_mod_four`: for `n ≡ 2 (mod 4)` and a prime `q = c(n-2) + 1` with `c ≡ 1 (mod 4)`, the
  exact value from length `c(q+1)` on is `l(n-2) + 1` for even `l` and `l(n-2) + 2` for odd `l`.
  The construction (`seed`, `glue`) stacks a plane over `q` symbols, with one symbol unused.
* `six_symbols`: every length `l ≥ 4` for `n = 6`.

The upper bounds combine two facts. `some_even_place`: at even length, with an even number of
strings, some place has the symbol of the first string `b` an even number of times. And
`even_place_le`: at such a place (when the counts are balanced, `balanced_top` and
`balanced_four`), the pairs of symbols give vectors that do not fit next to the strings
(`two_families`).
-/

set_option linter.unusedSimpArgs false

namespace XorPower

/-! ## Changing the symbol in one place -/

theorem sym_cons_succ (a : Nat) (x : Str) (i : Nat) : sym (a :: x) (i + 1) = sym x i := rfl

/-- The distance to `b` with the symbol in place `i` replaced by `c`. -/
theorem dist_set : ∀ (b x : Str) (i c : Nat), x.length = b.length → i < b.length →
    dist (b.set i c) x + (if sym x i = sym b i then 0 else 1) =
      dist b x + (if sym x i = c then 0 else 1)
  | [], _, _, _, _, hi => by simp at hi
  | _ :: _, [], _, _, h, _ => by simp at h
  | a :: b, e :: x, 0, c, _, _ => by
    show (if c = e then 0 else 1) + dist b x + (if e = a then 0 else 1) =
      (if a = e then 0 else 1) + dist b x + (if e = c then 0 else 1)
    (repeat' split) <;> omega
  | a :: b, e :: x, i + 1, c, h, hi => by
    have ih := dist_set b x i c (by simpa using h) (by simpa using hi)
    show (if a = e then 0 else 1) + dist (b.set i c) x + (if sym x i = sym b i then 0 else 1) =
      (if a = e then 0 else 1) + dist b x + (if sym x i = c then 0 else 1)
    omega

theorem mem_set_lt {n : Nat} {b : Str} (hb : ∀ a ∈ b, a < n) {c : Nat} (hc : c < n) (i : Nat) :
    ∀ a ∈ b.set i c, a < n := by
  intro a ha
  rcases List.mem_or_eq_of_mem_set ha with h | h
  · exact hb a h
  · omega

/-! ## Sums over chosen strings -/

theorem parity_countP (f : α → Bool) : ∀ (S : List α),
    parity (S.map f) = decide (S.countP f % 2 = 1)
  | [] => rfl
  | x :: S => by
    simp only [List.map_cons, parity, parity_countP f S, List.countP_cons]
    cases f x with
    | false => simp
    | true =>
      rcases Nat.mod_two_eq_zero_or_one (S.countP f) with e | e
      · have : (S.countP f + 1) % 2 = 1 := by omega
        simp [e, this]
      · have : (S.countP f + 1) % 2 = 0 := by omega
        simp [e, this]

/-- The product of `w` with the sum of the vectors `e x` over the chosen `x`. -/
theorem form_comb_map (n l : Nat) (e : α → Vec) (f : α → Bool) (w : Vec) : ∀ (S : List α),
    (∀ x ∈ S, Good n l (e x)) →
    form (comb (l * n) (S.map e) (S.map f)) w = parity (S.map fun x => f x && form (e x) w)
  | [], _ => form_zero _ w
  | x :: S, h => by
    have hx := h x (by simp)
    have hS : ∀ y ∈ S, Good n l (e y) := fun y hy => h y (by simp [hy])
    have hg : ∀ v ∈ S.map e, Good n l v := by
      intro v hv; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hv; exact hS y hy
    have ih := form_comb_map n l e f w S hS
    simp only [List.map_cons, parity]
    cases f x with
    | true =>
      simp only [comb, Bool.true_and]
      rw [form_add _ _ _ (by rw [hx.length, (comb_good n l _ _ hg).length]), ih]
    | false => simp only [comb, Bool.false_and, Bool.false_xor, ih]

/-! ## Two families of vectors -/

/-- If a sum of chosen vectors and constant blocks always shows which vectors were chosen, there
are at most `l(n-2)` vectors. -/
theorem blocks_decodable_le (n l : Nat) (hn : n % 2 = 0) (hn0 : 2 ≤ n) (L : List Vec)
    (hg : ∀ v ∈ L, Good n l v) (D : Vec → List Bool)
    (hD : ∀ T a, T.length = L.length → a.length = l → D (point n l L T a) = T) :
    L.length ≤ l * (n - 2) := by
  obtain ⟨r, hr⟩ : ∃ r, (allGood n l).Perm (points n l L ++ r) := by
    refine perm_of_subset _ _ ?_ ?_
    · refine List.pairwise_flatMap.2 ⟨?_, ?_⟩
      · intro T hT
        refine List.pairwise_map.2 ((nodup_allChoices l).imp_of_mem ?_)
        intro a b ha hb hne e
        have ha := length_of_mem_allChoices _ a ha
        have hb := length_of_mem_allChoices _ b hb
        have hc := (comb_good n l L T hg).length
        exact hne (blocks_inj n (by omega) a b (by omega) (add_cancel _ _ _
          (by rw [hc, blocks_length, ha]) (by rw [hc, blocks_length, hb]) e))
      · refine (nodup_allChoices L.length).imp_of_mem ?_
        intro T T' hT hT' hne x hx y hy e
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
        obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
        apply hne
        rw [← hD T a (length_of_mem_allChoices _ T hT) (length_of_mem_allChoices _ a ha), e,
          hD T' b (length_of_mem_allChoices _ T' hT') (length_of_mem_allChoices _ b hb)]
    · intro x hx
      obtain ⟨T, _, hx⟩ := List.mem_flatMap.1 hx
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
      have hb := blocks_good n hn a
      rw [length_of_mem_allChoices _ a ha] at hb
      exact mem_allGood n l _ ((comb_good n l L T hg).add hb)
  have hc := hr.length_eq
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [length_allGood, List.length_append, length_points] at hc
  have h1 : 2 ^ (L.length + l) ≤ 2 ^ (l * m) := by omega
  have h2 := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).1 h1
  have h3 : l * m = l * (m + 1 - 2) + l := by
    rw [← Nat.mul_succ]; congr 1; omega
  omega

/-- Two families of vectors with even blocks: inside each family all products are 1, between them
all products are 0. If both have an even number of members, there are at most `l(n-2)` in all. -/
theorem two_families (n l : Nat) (hn : n % 2 = 0) (hn0 : 2 ≤ n) (L₁ L₂ : List Vec)
    (h₁ : ∀ v ∈ L₁, Good n l v) (h₂ : ∀ v ∈ L₂, Good n l v)
    (p₁ : L₁.Pairwise fun u v => form u v = true) (p₂ : L₂.Pairwise fun u v => form u v = true)
    (hc : ∀ u ∈ L₁, ∀ v ∈ L₂, form u v = false) (e₁ : L₁.length % 2 = 0)
    (e₂ : L₂.length % 2 = 0) : L₁.length + L₂.length ≤ l * (n - 2) := by
  have hg : ∀ v ∈ L₁ ++ L₂, Good n l v := fun v hv =>
    (List.mem_append.1 hv).elim (h₁ v) (h₂ v)
  have := blocks_decodable_le n l hn hn0 (L₁ ++ L₂) hg
    (fun x => decode L₁ x ++ decode L₂ x) (by
      intro T a hT ha
      rw [List.length_append] at hT
      rw [← List.take_append_drop L₁.length T]
      have ht₁ : (T.take L₁.length).length = L₁.length := by simp; omega
      have ht₂ : (T.drop L₁.length).length = L₂.length := by simp; omega
      generalize T.take L₁.length = T₁ at ht₁ ⊢
      generalize T.drop L₁.length = T₂ at ht₂ ⊢
      have g₁ := comb_good n l L₁ T₁ h₁
      have g₂ := comb_good n l L₂ T₂ h₂
      have l₁ := g₁.length
      have l₂ := g₂.length
      have f₂ : ∀ v ∈ L₁, form (comb (l * n) L₂ T₂) v = false := fun v hv =>
        form_comb_false n l v L₂ T₂ h₂ (fun d hd => by rw [form_comm]; exact hc v hv d hd)
      have f₁ : ∀ d ∈ L₂, form (comb (l * n) L₁ T₁) d = false := fun d hd =>
        form_comb_false n l d L₁ T₁ h₁ (fun u hu => hc u hu d hd)
      show decode L₁ (point n l (L₁ ++ L₂) (T₁ ++ T₂) a) ++
        decode L₂ (point n l (L₁ ++ L₂) (T₁ ++ T₂) a) = T₁ ++ T₂
      rw [decode_congr L₁ _ (comb (l * n) L₁ T₁) (List.map_congr_left fun v hv => by
          rw [form_point hg ha (List.mem_append.2 (Or.inl hv)),
            comb_append n l L₁ L₂ T₁ T₂ ht₁ h₁ h₂, form_add _ _ _ (by omega), f₂ v hv,
            Bool.xor_false]),
        decode_congr L₂ _ (comb (l * n) L₂ T₂) (List.map_congr_left fun d hd => by
          rw [form_point hg ha (List.mem_append.2 (Or.inr hd)),
            comb_append n l L₁ L₂ T₁ T₂ ht₁ h₁ h₂, form_add _ _ _ (by omega), f₁ d hd,
            Bool.false_xor]),
        decode_comb' n l L₁ T₁ ht₁ h₁ p₁ e₁, decode_comb' n l L₂ T₂ ht₂ h₂ p₂ e₂])
  rwa [List.length_append] at this

/-! ## How often each symbol occurs -/

/-- The number of strings of `S` with the symbol `c` in place `i`. -/
def freq (S : List Str) (i c : Nat) : Nat := S.countP fun x => sym x i == c

/-- The vector with 1s only in block `i`, at `c` and at the symbol of `b`. -/
def pairVec (n : Nat) (b : Str) (i c : Nat) : Vec := enc n b (b.set i c)

/-- `x` has neither `c` nor the symbol of `b` in place `i`. -/
def off (b : Str) (i c : Nat) (x : Str) : Bool := !(sym x i == sym b i || sym x i == c)

theorem form_enc {n : Nat} {b x y : Str} (hx : x.length = b.length) (hy : y.length = b.length)
    (hb : ∀ a ∈ b, a < n) (hx' : ∀ a ∈ x, a < n) (hy' : ∀ a ∈ y, a < n) :
    form (enc n b x) (enc n b y) = decide ((dist x y + dist x b + dist y b) % 2 = 1) := by
  unfold form; rw [enc_common n b x y hx hy hb hx' hy']

/-- What we use about the strings of a collection `b :: S`, relative to `b`. -/
theorem member {n l : Nat} {b : Str} {S : List Str} (h : OddSet n l (b :: S)) {x : Str}
    (hx : x ∈ S) : x.length = l ∧ (∀ a ∈ x, a < n) ∧ dist x b % 2 = 1 := by
  have h1 := h.1 x (by simp [hx])
  exact ⟨h1.1, h1.2, by rw [dist_comm]; exact (List.pairwise_cons.1 h.2).1 x hx⟩

theorem dist_set_self {b : Str} {i c : Nat} (hi : i < b.length) (hc : c ≠ sym b i) :
    dist (b.set i c) b = 1 := by
  have := dist_set b b i c rfl hi
  rw [ite_eq_left rfl, ite_eq_right (fun e => hc e.symm), dist_self] at this
  omega

theorem pair_good {n l : Nat} {b : Str} (hb : b.length = l) (hb' : ∀ a ∈ b, a < n) (i : Nat)
    {c : Nat} (hc : c < n) : Good n l (pairVec n b i c) := by
  have := enc_good n b (b.set i c) (by simp) hb' (mem_set_lt hb' hc i)
  rwa [hb] at this

theorem pair_quad {n : Nat} {b : Str} (hb' : ∀ a ∈ b, a < n) {i c : Nat} (hi : i < b.length)
    (hc : c < n) (hne : c ≠ sym b i) : quad (pairVec n b i c) = true := by
  unfold quad pairVec
  rw [enc_weight n b _ hb' (mem_set_lt hb' hc i), dist_set_self hi hne]; rfl

theorem form_pair {n l : Nat} {b : Str} {S : List Str} (h : OddSet n l (b :: S)) {x : Str}
    (hx : x ∈ S) {i c : Nat} (hi : i < l) (hc : c < n) (hne : c ≠ sym b i) :
    form (enc n b x) (pairVec n b i c) = off b i c x := by
  have hb := h.1 b (by simp)
  obtain ⟨h1, h2, h3⟩ := member h hx
  unfold pairVec
  rw [form_enc (by omega) (by simp) hb.2 h2 (mem_set_lt hb.2 hc i),
    dist_set_self (by omega) hne]
  have key := dist_set b x i c (by omega) (by omega)
  rw [dist_comm (b.set i c) x, dist_comm b x] at key
  by_cases e1 : sym x i = sym b i
  · rw [ite_eq_left e1, ite_eq_right (fun e => hne (e.symm.trans e1))] at key
    rw [show off b i c x = false by simp [off, e1]]
    exact decide_eq_false (by omega)
  · by_cases e2 : sym x i = c
    · rw [ite_eq_right e1, ite_eq_left e2] at key
      rw [show off b i c x = false by simp [off, e2]]
      exact decide_eq_false (by omega)
    · rw [ite_eq_right e1, ite_eq_right e2] at key
      rw [show off b i c x = true by simp [off, e1, e2]]
      exact decide_eq_true (by omega)

theorem form_pair_pair {n : Nat} {b : Str} (hb' : ∀ a ∈ b, a < n) {i a c : Nat}
    (hi : i < b.length) (ha : a < n) (hc : c < n) (hab : a ≠ sym b i) (hcb : c ≠ sym b i)
    (hac : a ≠ c) : form (pairVec n b i a) (pairVec n b i c) = true := by
  unfold pairVec
  rw [form_enc (by simp) (by simp) hb' (mem_set_lt hb' ha i) (mem_set_lt hb' hc i),
    dist_set_self hi hab, dist_set_self hi hcb]
  have key := dist_set b (b.set i c) i a (by simp) hi
  have e : sym (b.set i c) i = c := by
    simp [sym, List.getD_eq_getElem?_getD, hi]
  rw [e, ite_eq_right hcb, ite_eq_right (fun e => hac e.symm), dist_comm b,
    dist_set_self hi hcb] at key
  simp; omega

theorem count_off (b : Str) {i c : Nat} (hne : c ≠ sym b i) : ∀ (S : List Str),
    S.countP (off b i c) + freq S i (sym b i) + freq S i c = S.length
  | [] => rfl
  | x :: S => by
    have ih := count_off b hne S
    unfold freq at ih ⊢
    simp only [List.countP_cons, List.length_cons]
    by_cases e1 : sym x i = sym b i
    · have e2 : ¬ sym x i = c := fun e => hne (e.symm.trans e1)
      have e3 : ¬ sym b i = c := fun e => hne e.symm
      simp [off, e1, e3]; omega
    · by_cases e2 : sym x i = c
      · simp [off, e2, hne]; omega
      · simp [off, e1, e2]; omega

theorem count_not (f : α → Bool) (S : List α) :
    S.countP f + S.countP (fun x => !f x) = S.length := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    simp only [List.countP_cons, List.length_cons]
    cases f x <;> simp <;> omega

/-- The product of `x` with the sum of the chosen strings. -/
theorem form_comb_mem {n l : Nat} {b : Str} {S : List Str} (h : OddSet n l (b :: S))
    (f : Str → Bool) {x : Str} (hx : x ∈ S) :
    form (comb (l * n) (S.map (enc n b)) (S.map f)) (enc n b x) =
      (parity (S.map f) ^^ f x) := by
  have hA := anti_of_oddSet h
  have := form_comb' n l (S.map (enc n b)) (S.map f) (by simp) (fun v hv => (hA.1 v hv).1) hA.2
  rw [List.map_map, List.map_map] at this
  exact List.map_inj_left.1 this x hx

/-- The vector `pairVec` plus the sum of the strings chosen by `f`. -/
def shifted (n l : Nat) (b : Str) (S : List Str) (i c : Nat) (f : Str → Bool) : Vec :=
  add (pairVec n b i c) (comb (l * n) (S.map (enc n b)) (S.map f))

theorem shifted_good {n l : Nat} {b : Str} {S : List Str} (h : OddSet n l (b :: S)) {i c : Nat}
    (hc : c < n) (f : Str → Bool) : Good n l (shifted n l b S i c f) := by
  have hb := h.1 b (by simp)
  exact (pair_good hb.1 hb.2 i hc).add
    (comb_good n l _ _ fun v hv => ((anti_of_oddSet h).1 v hv).1)

theorem form_shifted {n l : Nat} {b : Str} {S : List Str} (h : OddSet n l (b :: S)) {x : Str}
    (hx : x ∈ S) {i c : Nat} (hi : i < l) (hc : c < n) (hne : c ≠ sym b i) (f : Str → Bool) :
    form (enc n b x) (shifted n l b S i c f) = (off b i c x ^^ (parity (S.map f) ^^ f x)) := by
  have hb := h.1 b (by simp)
  unfold shifted
  rw [form_comm, form_add _ _ _ (by rw [(pair_good hb.1 hb.2 i hc).length,
    (comb_good n l _ _ fun v hv => ((anti_of_oddSet h).1 v hv).1).length]),
    form_comb_mem h f hx, form_comm, form_pair h hx hi hc hne]

theorem count_true_map (f : α → Bool) (S : List α) : (S.map f).count true = S.countP f := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    simp only [List.map_cons, List.count_cons, List.countP_cons, ih]
    cases f x <;> rfl

/-- If the symbols `c` and `sym b i` do not occur equally often in place `i` (modulo 2), some
vector has product 1 with all strings. -/
theorem extend_one {n l : Nat} {b : Str} {S : List Str} (h : OddSet n l (b :: S)) {i c : Nat}
    (hi : i < l) (hc : c < n) (hne : c ≠ sym b i) (hG : S.countP (off b i c) % 2 = 1) :
    ∃ t, Good n l t ∧ ∀ x ∈ S, form (enc n b x) t = true :=
  ⟨shifted n l b S i c (off b i c), shifted_good h hc _, fun x hx => by
    rw [form_shifted h hx hi hc hne, parity_countP, decide_eq_true hG]
    cases off b i c x <;> rfl⟩

/-- If moreover the number of strings is right modulo 4, that vector can be chosen with
`quad = 1`. -/
theorem extend_quad {n l : Nat} {b : Str} {S : List Str} (h : OddSet n l (b :: S)) {i c : Nat}
    (hi : i < l) (hc : c < n) (hne : c ≠ sym b i) (hG : S.countP (off b i c) % 2 = 1)
    (h3 : S.length % 4 = 3) :
    ∃ t, Good n l t ∧ (∀ x ∈ S, form (enc n b x) t = true) ∧ quad t = true := by
  have hb := h.1 b (by simp)
  have hA := anti_of_oddSet h
  have hg : ∀ x ∈ S, Good n l (enc n b x) := fun x hx =>
    (hA.1 _ (List.mem_map.2 ⟨x, hx, rfl⟩)).1
  have hp := pair_good hb.1 hb.2 i hc
  have hq : ∀ f : Str → Bool, quad (shifted n l b S i c f) =
      ((true ^^ decide (S.countP f % 4 = 1 ∨ S.countP f % 4 = 2)) ^^
        decide (S.countP (fun x => f x && off b i c x) % 2 = 1)) := by
    intro f
    have hcg := comb_good n l (S.map (enc n b)) (S.map f) fun v hv => (hA.1 v hv).1
    unfold shifted
    rw [quad_add _ _ (by rw [hp.length, hcg.length]) hp.even hcg.even,
      pair_quad hb.2 (by omega) hc hne, quad_comb n l _ _ (by simp) hA, count_true_map,
      form_comm, form_comb_map n l _ f _ S hg,
      List.map_congr_left (g := fun x => f x && off b i c x) fun x hx => by
        rw [form_pair h hx hi hc hne], parity_countP]
  have hsum := count_not (off b i c) S
  rcases (by omega : S.countP (off b i c) % 4 = 1 ∨ S.countP (off b i c) % 4 = 3) with h1 | h1
  · refine ⟨shifted n l b S i c (off b i c), shifted_good h hc _, fun x hx => ?_, ?_⟩
    · rw [form_shifted h hx hi hc hne, parity_countP, decide_eq_true hG]
      cases off b i c x <;> rfl
    · rw [hq, decide_eq_true (Or.inl h1)]
      have : (fun x => off b i c x && off b i c x) = off b i c := by
        funext x; cases off b i c x <;> rfl
      rw [this, decide_eq_true hG]; rfl
  · refine ⟨shifted n l b S i c (fun x => !off b i c x), shifted_good h hc _, fun x hx => ?_, ?_⟩
    · rw [form_shifted h hx hi hc hne, parity_countP, decide_eq_false (by omega)]
      cases off b i c x <;> rfl
    · rw [hq, decide_eq_false (by omega)]
      have : (fun x => !off b i c x && off b i c x) = fun _ => false := by
        funext x; cases off b i c x <;> rfl
      rw [this, List.countP_eq_zero.2 (fun _ _ e => Bool.noConfusion e)]; rfl

theorem pairwise_true {n l : Nat} {b : Str} {S : List Str} (h : OddSet n l (b :: S)) {t : Vec}
    (ht : ∀ x ∈ S, form (enc n b x) t = true) :
    (t :: S.map (enc n b)).Pairwise fun u v => form u v = true := by
  refine List.pairwise_cons.2 ⟨fun v hv => ?_, (anti_of_oddSet h).2⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
  rw [form_comm]; exact ht x hx

/-- With `l(n-2) + 2` strings, all symbols occur equally often in a place, modulo 2. -/
theorem balanced_top {n l : Nat} (hn : n % 2 = 0) (hn0 : 2 ≤ n) {b : Str} {S : List Str}
    (h : OddSet n l (b :: S)) (hS : S.length = l * (n - 2) + 1) {i c : Nat} (hi : i < l)
    (hc : c < n) (hne : c ≠ sym b i) : S.countP (off b i c) % 2 = 0 := by
  apply Decidable.byContradiction
  intro hG
  obtain ⟨t, ht, ht'⟩ := extend_one h hi hc hne (by omega)
  have hev := even_mul l n hn
  have := two_families n l hn hn0 (t :: S.map (enc n b)) [] (fun v hv => by
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ht
      · exact ((anti_of_oddSet h).1 v hv).1) (by simp) (pairwise_true h ht') List.Pairwise.nil
    (by simp) (by simp; omega) rfl
  simp at this; omega

/-- The same for `l(n-2)` strings, if `n` is a multiple of 4 and `l` leaves remainder 2. -/
theorem balanced_four {k l : Nat} (hl : l % 4 = 2) {b : Str} {S : List Str}
    (h : OddSet (4 * (k + 1)) l (b :: S)) (hS : S.length + 1 = l * (4 * (k + 1) - 2)) {i c : Nat}
    (hi : i < l) (hc : c < 4 * (k + 1)) (hne : c ≠ sym b i) :
    S.countP (off b i c) % 2 = 0 := by
  apply Decidable.byContradiction
  intro hG
  have h4 : l * (4 * (k + 1) - 2) % 4 = 0 := by
    rw [Nat.mul_mod, hl, show (4 * (k + 1) - 2) % 4 = 2 by omega]
  obtain ⟨t, ht, ht', hq⟩ := extend_quad h hi hc hne (by omega) (by omega)
  have hA : Anti (4 * (k + 1)) l (t :: S.map (enc (4 * (k + 1)) b)) :=
    ⟨fun v hv => by
      rcases List.mem_cons.1 hv with rfl | hv
      · exact ⟨ht, hq⟩
      · exact (anti_of_oddSet h).1 v hv, pairwise_true h ht'⟩
  have := anti_sign k l _ hA (by simp; omega)
  omega

/-! ## A place where the symbol of `b` occurs an even number of times -/

theorem freq_cons (x : Str) (S : List Str) (i c : Nat) :
    freq (x :: S) i c = freq S i c + (if sym x i = c then 1 else 0) := by
  unfold freq
  rw [List.countP_cons]
  by_cases e : sym x i = c <;> simp [e]

/-- Strings with neither `b`'s symbol nor `c'`, split by whether they have `c`. -/
theorem count_off_off (b : Str) {i c c' : Nat} (hcb : c ≠ sym b i) (hcc : c ≠ c') :
    ∀ S : List Str,
      S.countP (fun x => off b i c' x && off b i c x) + freq S i c = S.countP (off b i c')
  | [] => rfl
  | x :: S => by
    have ih := count_off_off b hcb hcc S
    rw [freq_cons, List.countP_cons, List.countP_cons]
    have n1 := Ne.symm hcb
    have n2 := Ne.symm hcc
    by_cases e1 : sym x i = sym b i
    · have e2 : sym x i ≠ c := fun e => hcb (e.symm.trans e1)
      simp [off, e1, e2, hcb, hcc, n1, n2] at ih ⊢; omega
    · by_cases e2 : sym x i = c
      · have e3 : sym x i ≠ c' := fun e => hcc (e2.symm.trans e)
        simp [off, e1, e2, e3, hcb, hcc, n1, n2] at ih ⊢; omega
      · by_cases e3 : sym x i = c'
        · simp [off, e1, e2, e3, hcb, hcc, n1, n2] at ih ⊢; omega
        · simp [off, e1, e2, e3, hcb, hcc, n1, n2] at ih ⊢; omega

theorem t_orth {n l : Nat} {b : Str} {S : List Str} (h : OddSet n l (b :: S)) {i c : Nat}
    (hi : i < l) (hc : c < n) (hne : c ≠ sym b i) (hbal : S.countP (off b i c) % 2 = 0)
    {x : Str} (hx : x ∈ S) : form (enc n b x) (shifted n l b S i c (off b i c)) = false := by
  rw [form_shifted h hx hi hc hne, parity_countP, decide_eq_false (by omega)]
  cases off b i c x <;> rfl

theorem t_pair {n l : Nat} {b : Str} {S : List Str} (h : OddSet n l (b :: S)) {i c c' : Nat}
    (hi : i < l) (hc : c < n) (hc' : c' < n) (hne : c ≠ sym b i) (hne' : c' ≠ sym b i)
    (hcc : c ≠ c') (hbal' : S.countP (off b i c') % 2 = 0) (hfc : freq S i c % 2 = 0) :
    form (shifted n l b S i c (off b i c)) (shifted n l b S i c' (off b i c')) = true := by
  obtain ⟨hbl, hbs⟩ := h.1 b (by simp)
  have hA := anti_of_oddSet h
  have hg : ∀ x ∈ S, Good n l (enc n b x) := fun x hx =>
    (hA.1 _ (List.mem_map.2 ⟨x, hx, rfl⟩)).1
  have hgL : ∀ v ∈ S.map (enc n b), Good n l v := fun v hv => (hA.1 v hv).1
  have hp := pair_good hbl hbs i hc
  have hcg := comb_good n l (S.map (enc n b)) (S.map (off b i c)) hgL
  have h1 : form (comb (l * n) (S.map (enc n b)) (S.map (off b i c)))
      (shifted n l b S i c' (off b i c')) = false :=
    form_comb_false n l _ _ _ hgL (fun v hv => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
      exact t_orth h hi hc' hne' hbal' hx)
  have h2 : form (shifted n l b S i c' (off b i c')) (pairVec n b i c) = true := by
    have hp' := pair_good hbl hbs i hc'
    have hcg' := comb_good n l (S.map (enc n b)) (S.map (off b i c')) hgL
    have hcnt := count_off_off b hne hcc S
    show form (add (pairVec n b i c') (comb (l * n) (S.map (enc n b)) (S.map (off b i c'))))
      (pairVec n b i c) = true
    rw [form_add _ _ _ (by rw [hp'.length, hcg'.length]),
      form_pair_pair hbs (by omega) hc' hc hne' hne (fun e => hcc e.symm),
      form_comb_map n l (enc n b) (off b i c') _ S hg,
      List.map_congr_left (g := fun x => off b i c' x && off b i c x) fun x hx => by
        rw [form_pair h hx hi hc hne], parity_countP, decide_eq_false (by omega)]
    rfl
  show form (add (pairVec n b i c) (comb (l * n) (S.map (enc n b)) (S.map (off b i c))))
    (shifted n l b S i c' (off b i c')) = true
  rw [form_add _ _ _ (by rw [hp.length, hcg.length]), h1, form_comm, h2]
  rfl

/-- At a balanced place where the symbol of `b` occurs an even number of times, the new vectors
of any even number of other symbols can join the strings: the total stays at most `l(n-2)`. -/
theorem even_place_le {n l : Nat} (hn : n % 2 = 0) (hn0 : 2 ≤ n) {b : Str} {S : List Str}
    (h : OddSet n l (b :: S)) (hK : S.length % 2 = 1) {i : Nat} (hi : i < l)
    (hbal : ∀ c, c < n → c ≠ sym b i → S.countP (off b i c) % 2 = 0)
    (heven : freq (b :: S) i (sym b i) % 2 = 0) (cs : List Nat) (hcs : cs.Nodup)
    (hcs' : ∀ c ∈ cs, c < n ∧ c ≠ sym b i) (hev : cs.length % 2 = 0) :
    (S.length - 1) + cs.length ≤ l * (n - 2) := by
  have hA := anti_of_oddSet h
  have hfb : freq S i (sym b i) % 2 = 1 := by
    rw [freq_cons, ite_eq_left rfl] at heven; omega
  have hfc : ∀ c ∈ cs, freq S i c % 2 = 0 := by
    intro c hc
    obtain ⟨hcn, hcb⟩ := hcs' c hc
    have := count_off b hcb S
    have := hbal c hcn hcb
    omega
  let t : Nat → Vec := fun c => shifted n l b S i c (off b i c)
  have := two_families n l hn hn0 (S.map (enc n b)).tail (cs.map t)
    (fun v hv => (hA.1 v (List.mem_of_mem_tail hv)).1)
    (fun v hv => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
      exact shifted_good h (hcs' c hc).1 _)
    (hA.2.sublist (List.tail_sublist _))
    (List.pairwise_map.2 (hcs.imp_of_mem fun {c c'} hc hc' hne =>
      t_pair h hi (hcs' c hc).1 (hcs' c' hc').1 (hcs' c hc).2 (hcs' c' hc').2 hne
        (hbal c' (hcs' c' hc').1 (hcs' c' hc').2) (hfc c hc)))
    (fun u hu v hv => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (List.mem_of_mem_tail hu)
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hv
      exact t_orth h hi (hcs' c hc).1 (hcs' c hc).2 (hbal c (hcs' c hc).1 (hcs' c hc).2) hx)
    (by simp; omega) (by simpa using hev)
  simpa using this

/-! ## Adding up the frequencies of `b`'s symbols -/

theorem sumTo_succ' (f : Nat → Nat) : ∀ k, sumTo f (k + 1) = f 0 + sumTo (fun j => f (j + 1)) k
  | 0 => by simp [sumTo]
  | k + 1 => by
    have := sumTo_succ' f k
    show sumTo f (k + 1) + f (k + 1) = f 0 + (sumTo (fun j => f (j + 1)) k + f (k + 1))
    omega

theorem dist_sumTo : ∀ (x y : Str), y.length = x.length →
    dist x y = sumTo (fun p => if sym x p = sym y p then 0 else 1) x.length
  | [], _, _ => by simp [dist, sumTo]
  | _ :: _, [], h => by simp at h
  | a :: x, c :: y, h => by
    have ih := dist_sumTo x y (by simpa using h)
    rw [List.length_cons, sumTo_succ']
    show (if a = c then 0 else 1) + dist x y =
      (if a = c then 0 else 1) + sumTo (fun j => if sym x j = sym y j then 0 else 1) x.length
    rw [ih]

theorem sumTo_odd (f : Nat → Nat) : ∀ k, (∀ j, j < k → f j % 2 = 1) → sumTo f k % 2 = k % 2
  | 0, _ => rfl
  | k + 1, h => by
    have := sumTo_odd f k (fun j hj => h j (by omega))
    have := h k (by omega)
    simp only [sumTo]; omega

/-- For even length, summing over the places the number of strings that agree with `b` there. -/
theorem freq_sum {l : Nat} (hl : l % 2 = 0) (b : Str) (hb : b.length = l) : ∀ (S : List Str),
    (∀ x ∈ S, x.length = l ∧ dist x b % 2 = 1) →
    sumTo (fun i => freq S i (sym b i)) l % 2 = S.length % 2
  | [], _ => by rw [sumTo_zero (fun i => freq [] i (sym b i)) l (fun _ _ => rfl)]; rfl
  | x :: S, h => by
    have ih := freq_sum hl b hb S (fun y hy => h y (by simp [hy]))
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
    rw [e5, e1, List.length_cons]
    omega

/-- With even length and an odd number of other strings, the symbol of `b` occurs an even number
of times in some place. -/
theorem some_even_place {n l : Nat} (hl : l % 2 = 0) {b : Str} {S : List Str}
    (h : OddSet n l (b :: S)) (hK : S.length % 2 = 1) :
    ∃ i, i < l ∧ freq (b :: S) i (sym b i) % 2 = 0 := by
  apply Classical.byContradiction
  intro hno
  have hodd : ∀ j, j < l → freq (b :: S) j (sym b j) % 2 = 1 := fun j hj =>
    Nat.mod_two_ne_zero.1 fun e => hno ⟨j, hj, e⟩
  have hbl := (h.1 b (by simp)).1
  have h1 := sumTo_odd _ l hodd
  have h2 := freq_sum hl b hbl S (fun x hx => by
    obtain ⟨hl', _, hd⟩ := member h hx
    exact ⟨hl', hd⟩)
  have e1 := sumTo_add (fun i => freq S i (sym b i)) (fun _ => 1) l
  have e2 : sumTo (fun i => freq (b :: S) i (sym b i)) l =
      sumTo (fun i => freq S i (sym b i) + 1) l :=
    sumTo_congr l (fun j _ => by rw [freq_cons, ite_eq_left rfl])
  have e3 := sumTo_le (fun _ => 1) 1 l (fun _ _ => Nat.le_refl 1)
  have e4 := sumTo_compl (fun _ => 0) l (fun _ _ => Nat.zero_le 1)
  rw [sumTo_zero _ l (fun _ _ => rfl)] at e4
  simp only [Nat.sub_zero] at e4
  rw [e2, e1] at h1
  omega

/-- `m` different symbols, at most `m`, all different from `s`. -/
theorem avoid (s m : Nat) : ∃ cs : List Nat, cs.Nodup ∧ cs.length = m ∧ ∀ c ∈ cs, c ≤ m ∧ c ≠ s :=
  ⟨(List.range m).map fun j => if j < s then j else j + 1,
    List.pairwise_map.2 (List.nodup_range.imp_of_mem fun {a a'} _ _ hne e => hne (by
      by_cases h1 : a < s <;> by_cases h2 : a' < s <;> simp [h1, h2] at e <;> omega)),
    by simp,
    fun c hc => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hc
      have := List.mem_range.1 hj
      by_cases h1 : j < s <;> simp [h1] <;> omega⟩

/-! ## The new upper bounds -/

/-- **Even length.** For even `n ≥ 4` and even `l`, no collection has more than `l(n-2) + 1`
strings. -/
theorem upper_even_length (n l : Nat) (hn : n % 2 = 0) (h4 : 4 ≤ n) (hl : l % 2 = 0)
    (S : List Str) (h : OddSet n l S) : S.length ≤ l * (n - 2) + 1 := by
  apply Nat.le_of_not_lt
  intro hlt
  have hup := upper_even n l hn (by omega) S h
  cases S with
  | nil => simp at hlt
  | cons b S =>
    simp only [List.length_cons] at hlt hup
    have hS : S.length = l * (n - 2) + 1 := by omega
    have hev := even_mul l n hn
    obtain ⟨i, hi, he⟩ := some_even_place hl h (by omega)
    obtain ⟨cs, hcn, hcl, hcs⟩ := avoid (sym b i) 2
    have := even_place_le hn (by omega) h (by omega) hi
      (fun c hc hne => balanced_top hn (by omega) h hS hi hc hne) he cs hcn
      (fun c hc => ⟨by have := (hcs c hc).1; omega, (hcs c hc).2⟩) (by omega)
    omega

/-- **Multiples of 4, length 2 mod 4.** For `n = 4k ≥ 8` and `l ≡ 2 (mod 4)`, no collection has
more than `l(n-2) - 1` strings. -/
theorem upper_four_two (k l : Nat) (hk : 2 ≤ k) (hl : l % 4 = 2) (S : List Str)
    (h : OddSet (4 * k) l S) : S.length ≤ l * (4 * k - 2) - 1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hup := upper (j + 1) l (by omega) S h
  rw [extra_mod l 2 (by omega)] at hup
  have hbig : 2 * 6 ≤ l * (4 * (j + 1) - 2) := Nat.mul_le_mul (by omega) (by omega)
  have h4 : l * (4 * (j + 1) - 2) % 4 = 0 := by
    rw [Nat.mul_mod, hl, show (4 * (j + 1) - 2) % 4 = 2 by omega]
  apply Nat.le_of_not_lt
  intro hlt
  cases S with
  | nil => simp at hlt
  | cons b S =>
    simp only [List.length_cons] at hlt hup
    have hS : S.length + 1 = l * (4 * (j + 1) - 2) := by
      have : extra 2 = 0 := rfl
      omega
    obtain ⟨i, hi, hev⟩ := some_even_place (by omega) h (by omega)
    obtain ⟨cs, hcn, hcl, hcs⟩ := avoid (sym b i) 4
    have := even_place_le (n := 4 * (j + 1)) (by omega) (by omega) h (by omega) hi
      (fun c hc hne => balanced_four hl h hS hi hc hne) hev cs hcn
      (fun c hc => ⟨by have := (hcs c hc).1; omega, (hcs c hc).2⟩) (by omega)
    omega

/-! ## Exact values -/

/-- For every even `n ≥ 4` and every length `l ≡ 0 (mod 4)`, the maximum is `l(n-2) + 1`. -/
theorem length_zero_mod_four (n l : Nat) (hn : n % 2 = 0) (h4 : 4 ≤ n) (hl : l % 4 = 0) :
    Largest n l (l * (n - 2) + 1) := by
  refine ⟨?_, fun S h => upper_even_length n l hn h4 (by omega) S h⟩
  obtain ⟨S, hS, hm⟩ := lower n l (by omega) (by omega)
  exact ⟨S, hS, by rw [hm, extra_mod l 0 (by omega)]; rfl⟩

/-- For `n = 4k ≥ 8` and `l = 6, 10, 14, ...`, the maximum is `l(n-2) - 1`. -/
theorem multiple_of_four_two (k l : Nat) (hk : 2 ≤ k) (hl : l % 4 = 2) (h6 : 6 ≤ l) :
    Largest (4 * k) l (l * (4 * k - 2) - 1) :=
  ⟨lower_two (4 * k) l (by omega) hl h6, upper_four_two k l hk hl⟩

/-- `l(n-2)` plus 1, 2, -1, 0 for `l ≡ 0, 1, 2, 3 (mod 4)`. -/
def formula (n l : Nat) : Nat := if l % 4 = 2 then l * (n - 2) - 1 else l * (n - 2) + extra l

/-- **Multiples of 4.** For `n = 8, 12, 16, ...` the formula holds for every length except 2. -/
theorem multiple_of_four (k l : Nat) (hk : 2 ≤ k) (hl : l ≠ 2) :
    Largest (4 * k) l (formula (4 * k) l) := by
  unfold formula
  split
  · exact multiple_of_four_two k l hk (by assumption) (by omega)
  · exact main k l (by omega) (by assumption)

example : Largest 8 6 35 ∧ Largest 12 10 99 ∧ Largest 6 4 17 ∧ Largest 6 8 33 :=
  ⟨multiple_of_four_two 2 6 (by decide) (by decide) (by decide),
    multiple_of_four_two 3 10 (by decide) (by decide) (by decide),
    length_zero_mod_four 6 4 (by decide) (by decide) (by decide),
    length_zero_mod_four 6 8 (by decide) (by decide) (by decide)⟩


/-! ## Gluing on a collection that has a partner -/

/-- Replace the strings `r` of `s₀ :: R` by `r ++ p`, and add `s₀ ++ t` for the strings `t` of
`T`. If `p` is at even distance from all of `T`, the result is again an odd collection. -/
theorem glue {n l₁ l₂ : Nat} {s₀ : Str} {R T : List Str} {p : Str}
    (hS : OddSet n l₁ (s₀ :: R)) (hT : OddSet n l₂ T) (hp : p.length = l₂)
    (hp' : ∀ a ∈ p, a < n) (hpT : ∀ t ∈ T, dist p t % 2 = 0) :
    OddSet n (l₁ + l₂) (R.map (· ++ p) ++ T.map (s₀ ++ ·)) := by
  obtain ⟨hs0l, hs0s⟩ := hS.1 s₀ (by simp)
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      obtain ⟨hrl, hrs⟩ := hS.1 r (by simp [hr])
      refine ⟨by simp [hrl, hp], fun a ha => ?_⟩
      rcases List.mem_append.1 ha with ha | ha
      · exact hrs a ha
      · exact hp' a ha
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
      obtain ⟨htl, hts⟩ := hT.1 t ht
      refine ⟨by simp [htl, hs0l], fun a ha => ?_⟩
      rcases List.mem_append.1 ha with ha | ha
      · exact hs0s a ha
      · exact hts a ha
  · refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
    · refine List.pairwise_map.2 ((List.pairwise_cons.1 hS.2).2.imp_of_mem ?_)
      intro r r' hr hr' hrr
      rw [dist_append _ _ _ _ (by rw [(hS.1 r (by simp [hr])).1, (hS.1 r' (by simp [hr'])).1]),
        dist_self]
      simpa using hrr
    · refine List.pairwise_map.2 (hT.2.imp_of_mem ?_)
      intro t t' _ _ htt
      rw [dist_append _ _ _ _ rfl, dist_self]
      simpa using htt
    · intro x hx y hy
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hy
      have h1 := (List.pairwise_cons.1 hS.2).1 r hr
      rw [dist_append _ _ _ _ (by rw [(hS.1 r (by simp [hr])).1, hs0l]), dist_comm r s₀]
      have := hpT t ht
      omega

theorem glue_exists {n l₁ l₂ m : Nat} (hS : ∃ S, OddSet n l₁ S ∧ S.length = m + 1)
    {T : List Str} (hT : OddSet n l₂ T) {p : Str} (hp : p.length = l₂) (hp' : ∀ a ∈ p, a < n)
    (hpT : ∀ t ∈ T, dist p t % 2 = 0) :
    ∃ S, OddSet n (l₁ + l₂) S ∧ S.length = m + T.length := by
  obtain ⟨S, hS, hm⟩ := hS
  cases S with
  | nil => simp at hm
  | cons s₀ R => exact ⟨_, glue hS hT hp hp' hpT, by simp at hm ⊢; omega⟩

/-- More symbols are allowed. -/
theorem OddSet.mono {n n' l : Nat} {S : List Str} (h : OddSet n l S) (hn : n ≤ n') :
    OddSet n' l S :=
  ⟨fun u hu => ⟨(h.1 u hu).1, fun a ha => by have := (h.1 u hu).2 a ha; omega⟩, h.2⟩

theorem dist_replicate (q : Nat) : ∀ w : Str, (∀ a ∈ w, a ≠ q) →
    dist (List.replicate w.length q) w = w.length
  | [], _ => rfl
  | a :: w, h => by
    have ih := dist_replicate q w (fun b hb => h b (by simp [hb]))
    have ha : q ≠ a := fun e => h a (by simp) e.symm
    simp only [List.length_cons, List.replicate_succ, dist, ha, ite_false, ih]
    omega

theorem sq_eq (a : Nat) : (a + 1) ^ 2 = a * (a + 2) + 1 := by
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega

/-- **The seed.** Let `n ≡ 2 (mod 4)`, `c ≡ 1 (mod 4)` and `q = c(n-2) + 1` prime. Replacing the
symbols of a plane over `q` symbols by `q + 1` strings of length `c` gives `q^2` strings of length
`L = c(q+1)`, which is `L(n-2) + 1`. The string for the unused symbol, repeated, is at even
distance from all of them. -/
theorem seed (n c : Nat) (hn : n % 4 = 2) (h6 : 6 ≤ n) (hc : c % 4 = 1)
    (hq : IsPrime (c * (n - 2) + 1)) :
    ∃ T p, OddSet n (c * (c * (n - 2) + 2)) T ∧
      T.length = c * (c * (n - 2) + 2) * (n - 2) + 1 ∧
      p.length = c * (c * (n - 2) + 2) ∧ (∀ a ∈ p, a < n) ∧ ∀ t ∈ T, dist p t % 2 = 0 := by
  have h4 : (n - 2) % 4 = 0 := by omega
  have hodd : (c * (n - 2) + 1) % 2 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod, show (n - 2) % 2 = 0 by omega]; simp
  obtain ⟨inner, hi, hQ⟩ := lower n c (by omega) (by omega)
  rw [extra_mod c 1 (by omega)] at hQ
  have hQ' : inner.length = c * (n - 2) + 1 + 1 := hQ
  obtain ⟨ho, hsz⟩ := simplex _ 2 hq hodd
  have hlen : len (c * (n - 2) + 1) 2 = c * (n - 2) + 2 := by simp [len]; omega
  rw [hlen] at ho
  have ho' := ho.mono (Nat.le_succ _)
  refine ⟨_, stackStr inner (List.replicate (c * (n - 2) + 2) (c * (n - 2) + 1)),
    stack hi hQ' ho', ?_, ?_, ?_, ?_⟩
  · rw [List.length_map, hsz, sq_eq, Nat.mul_right_comm]
  · obtain ⟨h1, _⟩ := stackStr_spec hi hQ' (List.replicate (c * (n - 2) + 2) (c * (n - 2) + 1))
      (fun a ha => by rw [(List.mem_replicate.1 ha).2]; omega)
    rw [h1, List.length_replicate]
  · exact (stackStr_spec hi hQ' _ (fun a ha => by rw [(List.mem_replicate.1 ha).2]; omega)).2
  · intro t ht
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ht
    obtain ⟨hwl, hws⟩ := ho.1 w hw
    have hd := stack_dist hi hQ' (List.replicate (c * (n - 2) + 2) (c * (n - 2) + 1)) w
      (by rw [List.length_replicate, hwl])
      (fun a ha => by rw [(List.mem_replicate.1 ha).2]; omega)
      (fun a ha => by have := hws a ha; omega)
    rw [hd, ← hwl, dist_replicate _ w (fun a ha => by have := hws a ha; omega), hwl]
    omega

/-! ## `n = 6, 10, 14, ...` -/

/-- **Two modulo 4.** Let `n ≡ 2 (mod 4)` with `n ≥ 6`, let `c ≡ 1 (mod 4)` and let
`q = c(n-2) + 1` be prime. Then from length `L = c(q+1)` on, the maximum is `l(n-2) + 1` for even
`l` and `l(n-2) + 2` for odd `l`. (For `l ≡ 0, 1 (mod 4)` this holds for every `l`.) -/
theorem two_mod_four (n c l : Nat) (hn : n % 4 = 2) (h6 : 6 ≤ n) (hc : c % 4 = 1)
    (hq : IsPrime (c * (n - 2) + 1)) (hl : c * (c * (n - 2) + 2) ≤ l) :
    Largest n l (l * (n - 2) + if l % 2 = 0 then 1 else 2) := by
  have hn2 : n % 2 = 0 := by omega
  rcases (by omega : l % 4 = 0 ∨ l % 4 = 1 ∨ l % 4 = 2 ∨ l % 4 = 3) with h | h | h | h
  · rw [ite_eq_left (by omega : l % 2 = 0)]; exact length_zero_mod_four n l hn2 (by omega) h
  · rw [ite_eq_right (by omega : ¬ l % 2 = 0)]; exact remainder_one n l hn2 (by omega) h
  · rw [ite_eq_left (by omega : l % 2 = 0)]
    refine ⟨?_, upper_even_length n l hn2 (by omega) (by omega)⟩
    obtain ⟨T, p, hT, hTl, hp, hp', hpT⟩ := seed n c hn h6 hc hq
    have hL : (c * (c * (n - 2) + 2)) % 4 = 2 := by
      rw [Nat.mul_mod, hc, Nat.add_mod, Nat.mul_mod c, show (n - 2) % 4 = 0 by omega]; simp
    obtain ⟨t, ht⟩ : ∃ t, l = c * (c * (n - 2) + 2) + 4 * t := ⟨(l - c * (c * (n - 2) + 2)) / 4, by omega⟩
    obtain ⟨S, hS, hm⟩ := steps (by omega) ⟨T, hT, hTl⟩ t
    refine ⟨S, ht ▸ hS, ?_⟩
    have e1 : t * (4 * (n - 2)) = 4 * t * (n - 2) := by rw [Nat.mul_comm 4 t, Nat.mul_assoc]
    rw [hm, ht, Nat.add_mul]
    omega
  · rw [ite_eq_right (by omega : ¬ l % 2 = 0)]
    refine ⟨?_, upper_even n l hn2 (by omega)⟩
    obtain ⟨T, p, hT, hTl, hp, hp', hpT⟩ := seed n c hn h6 hc hq
    have hL : (c * (c * (n - 2) + 2)) % 4 = 2 := by
      rw [Nat.mul_mod, hc, Nat.add_mod, Nat.mul_mod c, show (n - 2) % 4 = 0 by omega]; simp
    obtain ⟨t, ht⟩ : ∃ t, l = 1 + c * (c * (n - 2) + 2) + 4 * t :=
      ⟨(l - 1 - c * (c * (n - 2) + 2)) / 4, by omega⟩
    obtain ⟨S1, hS1, hm1⟩ := base_one n
    obtain ⟨S2, hS2, hm2⟩ := glue_exists (m := n - 1) ⟨S1, hS1, by omega⟩ hT hp hp' hpT
    obtain ⟨S, hS, hm⟩ := steps (m := n - 1 + T.length - 1) (by omega)
      ⟨S2, hS2, by rw [hm2, hTl]; omega⟩ t
    refine ⟨S, ht ▸ hS, ?_⟩
    have e1 : (1 + c * (c * (n - 2) + 2) + 4 * t) * (n - 2) =
        (n - 2) + c * (c * (n - 2) + 2) * (n - 2) + t * (4 * (n - 2)) := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm 4 t, Nat.mul_assoc t 4 (n - 2)]
    rw [hm, ht, e1, hTl]
    omega

/-- **Six symbols.** For every length `l ≥ 4`, the maximum is `4l + 1` for even `l` and `4l + 2`
for odd `l`. -/
theorem six_symbols (l : Nat) (hl : 4 ≤ l) : Largest 6 l (4 * l + if l % 2 = 0 then 1 else 2) := by
  have e : ∀ m, l * (6 - 2) + m = 4 * l + m := fun m => by rw [Nat.mul_comm]
  rcases (by omega : l % 4 = 0 ∨ l % 4 = 1 ∨ 6 ≤ l) with h | h | h
  · rw [ite_eq_left (by omega : l % 2 = 0), ← e]; exact length_zero_mod_four 6 l (by decide) (by decide) h
  · rw [ite_eq_right (by omega : ¬ l % 2 = 0), ← e]; exact remainder_one 6 l (by decide) (by decide) h
  · rw [← e]; exact two_mod_four 6 1 l (by decide) (by decide) (by decide) (by decide) h

example : Largest 6 6 25 ∧ Largest 6 7 30 ∧ Largest 14 14 169 ∧ Largest 18 19 306 ∧
    Largest 22 510 10201 :=
  ⟨six_symbols 6 (by decide), six_symbols 7 (by decide),
    two_mod_four 14 1 14 (by decide) (by decide) (by decide) (by decide) (by decide),
    two_mod_four 18 1 19 (by decide) (by decide) (by decide) (by decide) (by decide),
    two_mod_four 22 5 510 (by decide) (by decide) (by decide) (by decide) (by decide)⟩

#print axioms multiple_of_four
#print axioms upper_even_length
#print axioms two_mod_four
#print axioms six_symbols

end XorPower
