/-
  Length 6: Lemma 12 (the strings around a place without private symbols).
-/
import SixB

set_option linter.unusedSimpArgs false

namespace XorPower

/-! ## Counting lemmas for lists -/

theorem countP_and_le' (P Q : α → Bool) (S : List α) :
    S.countP (fun x => P x && Q x) ≤ S.countP P := by
  induction S with
  | nil => simp
  | cons x S ih => simp only [List.countP_cons]; cases P x <;> cases Q x <;> simp <;> omega

theorem countP_eq_imp (P Q : α → Bool) (S : List α)
    (e : S.countP (fun x => P x && Q x) = S.countP P) : ∀ x ∈ S, P x = true → Q x = true := by
  induction S with
  | nil => simp
  | cons y S ih =>
    simp only [List.countP_cons] at e
    have h1 := countP_and_le' P Q S
    intro x hx hP
    rcases List.mem_cons.1 hx with rfl | hx
    · cases hq : Q x <;> simp [hP, hq] at e ⊢; omega
    · apply ih _ x hx hP
      by_cases hp : P y = true <;> by_cases hq : Q y = true <;> simp [hp, hq] at e ⊢ <;> omega

theorem countP_pos_mem {f : α → Bool} {S : List α} (h : 0 < S.countP f) : ∃ x ∈ S, f x = true := by
  rw [List.countP_pos_iff] at h; exact h

theorem countP_one_unique {f : α → Bool} {S : List α} (h : S.countP f = 1)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (fx : f x = true) (fy : f y = true) : x = y := by
  rw [List.countP_eq_length_filter] at h
  obtain ⟨z, hz⟩ := List.length_eq_one_iff.1 h
  have h1 : x ∈ S.filter f := List.mem_filter.2 ⟨hx, fx⟩
  have h2 : y ∈ S.filter f := List.mem_filter.2 ⟨hy, fy⟩
  rw [hz] at h1 h2; simp at h1 h2; rw [h1, h2]

theorem countP_or_disj (P Q R : α → Bool) (S : List α) (hd : ∀ x, ¬ (Q x = true ∧ R x = true)) :
    S.countP (fun x => P x && (Q x || R x)) = S.countP (fun x => P x && Q x) +
      S.countP (fun x => P x && R x) := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    simp only [List.countP_cons, ih]
    have := hd x
    cases P x <;> cases hq : Q x <;> cases hr : R x <;> simp_all <;> omega

/-! ## A class of three strings, as Lemma 10 (c) describes it -/

theorem freq_eq_countP (S : List Str) (p a : Nat) :
    freq S p a = S.countP fun x => decide (sym x p = a) := freq_eq S p a

theorem cnt2_eq (S : List Str) (p a q c : Nat) :
    cnt2 S p a q c = S.countP fun x => decide (sym x p = a) && decide (sym x q = c) := rfl

/-- Double counting the places where the strings of a class show `o`. -/
theorem sum_cnt2_roles (p a : Nat) (ρ o : Nat → Nat) : ∀ S : List Str,
    (∀ x ∈ S, sym x p = a → sumTo (fun k => if sym x (ρ k) = o k then 1 else 0) 4 = 2) →
    sumTo (fun k => cnt2 S p a (ρ k) (o k)) 4 = 2 * freq S p a
  | [], _ => by simp [cnt2, freq, sumTo]
  | x :: S, h => by
    have ih := sum_cnt2_roles p a ρ o S fun y hy => h y (by simp [hy])
    have e : ∀ k, k < 4 → cnt2 (x :: S) p a (ρ k) (o k) =
        cnt2 S p a (ρ k) (o k) + (if sym x p = a then (if sym x (ρ k) = o k then 1 else 0) else 0) := by
      intro k _; unfold cnt2; rw [List.countP_cons]
      by_cases e1 : sym x p = a <;> by_cases e2 : sym x (ρ k) = o k <;> simp [e1, e2]
    rw [sumTo_congr 4 e, sumTo_add, ih, freq_cons]
    by_cases e1 : sym x p = a
    · have := h x (by simp) e1
      simp only [e1, ite_true]; rw [this]; omega
    · simp only [e1, ite_false]; rw [sumTo_const]; omega

theorem four_one_three {v0 v1 v2 v3 : Nat} (h0 : v0 = 1 ∨ v0 = 3) (h1 : v1 = 1 ∨ v1 = 3)
    (h2 : v2 = 1 ∨ v2 = 3) (h3 : v3 = 1 ∨ v3 = 3) (hs : v0 + v1 + v2 + v3 = 6) :
    ∃ s, s < 4 ∧ ∀ k, k < 4 → ((if k = 0 then v0 else if k = 1 then v1 else if k = 2 then v2
      else v3) = if k = s then 3 else 1) := by
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rcases h3 with h3 | h3 <;> (try omega)
  · exact ⟨3, by omega, fun k hk => by rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with
      rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]⟩
  · exact ⟨2, by omega, fun k hk => by rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with
      rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]⟩
  · exact ⟨1, by omega, fun k hk => by rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with
      rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]⟩
  · exact ⟨0, by omega, fun k hk => by rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with
      rfl | rfl | rfl | rfl <;> simp [h0, h1, h2, h3]⟩

theorem countP_and_not (P Q : α → Bool) (S : List α) :
    S.countP (fun x => P x && !Q x) + S.countP (fun x => P x && Q x) = S.countP P := by
  induction S with
  | nil => rfl
  | cons x S ih => simp only [List.countP_cons]; cases P x <;> cases Q x <;> simp <;> omega

theorem sum4_ge3 {g : Nat → Nat} {j1 j2 j3 : Nat} (h1 : j1 < 4) (h2 : j2 < 4) (h3 : j3 < 4)
    (d12 : j1 ≠ j2) (d13 : j1 ≠ j3) (d23 : j2 ≠ j3) (g1 : g j1 = 1) (g2 : g j2 = 1) (g3 : g j3 = 1) :
    3 ≤ sumTo g 4 := by
  simp only [sumTo]
  rcases (by omega : j1 = 0 ∨ j1 = 1 ∨ j1 = 2 ∨ j1 = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : j3 = 0 ∨ j3 = 1 ∨ j3 = 2 ∨ j3 = 3) with rfl | rfl | rfl | rfl <;> omega

theorem sum4_exists {g : Nat → Nat} {s : Nat} (hs : s < 4) (hsum : sumTo g 4 = 2) (hgs : g s = 1)
    (hle : ∀ j, g j ≤ 1) : ∃ k, k < 4 ∧ k ≠ s ∧ g k = 1 := by
  apply Classical.byContradiction; intro hno
  have z : ∀ k, k < 4 → k ≠ s → g k = 0 := by
    intro k hk hks
    have := hle k
    rcases Nat.lt_or_ge (g k) 1 with h' | h'
    · omega
    · exact absurd ⟨k, hk, hks, by omega⟩ hno
  simp only [sumTo] at hsum
  have z0 := z 0; have z1 := z 1; have z2 := z 2; have z3 := z 3
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl <;>
    simp at z0 z1 z2 z3 <;> omega

/-- The description of a class of three strings that Lemma 10 (c) gives: the place `ρ s` where
all three show `o`, and the string `X k` with its single `o` at `ρ k`. -/
def Desc (S : List Str) (p q1 : Nat) (ρ e o : Nat → Nat) (a s : Nat) (X : Nat → Str)
    (c : Nat → Nat) : Prop :=
  s < 4 ∧
  (∀ k, k < 4 → k ≠ s → X k ∈ S ∧ sym (X k) p = a ∧ sym (X k) (ρ k) = o k ∧
    sym (X k) (ρ s) = o s ∧ (∀ k', k' < 4 → k' ≠ s → k' ≠ k → sym (X k) (ρ k') = c k') ∧
    (sym (X k) q1 = e 0 ∨ sym (X k) q1 = e 1 ∨ sym (X k) q1 = e 2)) ∧
  (∀ k, k < 4 → k ≠ s → c k ≠ o k ∧ cnt2 S p a (ρ k) (c k) = 2) ∧
  (∀ x ∈ S, sym x p = a → ∃ k, k < 4 ∧ k ≠ s ∧ x = X k) ∧
  (∀ k k', k < 4 → k' < 4 → k ≠ s → k' ≠ s → sym (X k) q1 = sym (X k') q1 → k = k')

theorem class3_desc {S : List Str} {p q1 : Nat} {ρ e o : Nat → Nat} {a : Nat}
    (he : e 0 ≠ e 1 ∧ e 0 ≠ e 2 ∧ e 1 ≠ e 2) (ha : freq S p a = 3)
    (c1 : ∀ i, i < 3 → cnt2 S p a q1 (e i) = 1)
    (c2 : ∀ k, k < 4 → (cnt2 S p a (ρ k) (o k) = 1 ∨ cnt2 S p a (ρ k) (o k) = 3) ∧
      ∀ c, c ≠ o k → cnt2 S p a (ρ k) c = 0 ∨ cnt2 S p a (ρ k) c = 2)
    (c4 : ∀ x ∈ S, sym x p = a → sumTo (fun k => if sym x (ρ k) = o k then 1 else 0) 4 = 2) :
    ∃ s X c, Desc S p q1 ρ e o a s X c := by
  have hfa : (S.countP fun x => decide (sym x p = a)) = 3 := by rw [← freq_eq_countP]; exact ha
  -- the place where all three strings show `o`
  have hsum := sum_cnt2_roles p a ρ o S c4
  rw [ha] at hsum
  simp only [sumTo] at hsum
  obtain ⟨s, hs, hsv⟩ := four_one_three (c2 0 (by omega)).1 (c2 1 (by omega)).1
    (c2 2 (by omega)).1 (c2 3 (by omega)).1 (by omega)
  have cntS : ∀ k, k < 4 → cnt2 S p a (ρ k) (o k) = if k = s then 3 else 1 := by
    intro k hk; have := hsv k hk
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> simpa using this
  have allS : ∀ x ∈ S, sym x p = a → sym x (ρ s) = o s := by
    have e := cntS s hs; simp only [ite_true] at e
    rw [cnt2_eq, ← hfa] at e
    intro x hx hxa
    have := countP_eq_imp (fun x => decide (sym x p = a)) (fun x => decide (sym x (ρ s) = o s)) S e
      x hx (by simp [hxa])
    simpa using this
  -- the pair symbols
  have pair : ∀ k, ∃ c, k < 4 → k ≠ s → c ≠ o k ∧ cnt2 S p a (ρ k) c = 2 := by
    intro k
    by_cases hk : k < 4 ∧ k ≠ s
    · have e1 := countP_and_not (fun x => decide (sym x p = a)) (fun x => decide (sym x (ρ k) = o k)) S
      have e2 := cntS k hk.1; simp only [hk.2, ite_false] at e2
      rw [cnt2_eq] at e2
      rw [e2, hfa] at e1
      obtain ⟨x, hx, hxf⟩ := countP_pos_mem (show 0 < S.countP (fun x => decide (sym x p = a) &&
        !decide (sym x (ρ k) = o k)) by omega)
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
        at hxf
      refine ⟨sym x (ρ k), fun _ _ => ⟨hxf.2, ?_⟩⟩
      have pos : 0 < cnt2 S p a (ρ k) (sym x (ρ k)) := by
        rw [cnt2_eq, List.countP_pos_iff]; exact ⟨x, hx, by simp [hxf.1]⟩
      rcases (c2 k hk.1).2 _ hxf.2 with h0 | h0 <;> omega
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  obtain ⟨c, hc⟩ := Classical.axiomOfChoice pair
  -- at `ρ k`, every string shows `o k` or `c k`
  have twoSyms : ∀ k, k < 4 → k ≠ s → ∀ x ∈ S, sym x p = a → sym x (ρ k) = o k ∨ sym x (ρ k) = c k := by
    intro k hk hks x hx hxa
    have hd : ∀ y : Str, ¬ (decide (sym y (ρ k) = o k) = true ∧ decide (sym y (ρ k) = c k) = true) := by
      intro y ⟨h1, h2⟩; simp at h1 h2; exact (hc k hk hks).1 (h2 ▸ h1)
    have e := countP_or_disj (fun x => decide (sym x p = a)) (fun y => decide (sym y (ρ k) = o k))
      (fun y => decide (sym y (ρ k) = c k)) S hd
    have e2 := cntS k hk; simp only [hks, ite_false] at e2
    have e3 := (hc k hk hks).2
    rw [cnt2_eq] at e2 e3
    rw [e2, e3] at e
    have e' := e.trans (show 1 + 2 = S.countP (fun x => decide (sym x p = a)) by omega)
    have := countP_eq_imp _ _ S e' x hx (by simp [hxa])
    simpa using this
  -- each string has exactly one more place with `o`
  have ind_le : ∀ (x : Str) j, (fun k => if sym x (ρ k) = o k then 1 else 0) j ≤ 1 := by
    intro x j; simp only; split <;> omega
  have oneMore : ∀ x ∈ S, sym x p = a → ∃ k, k < 4 ∧ k ≠ s ∧ sym x (ρ k) = o k := by
    intro x hx hxa
    obtain ⟨k, hk, hks, hk1⟩ := sum4_exists hs (c4 x hx hxa) (by simp [allS x hx hxa]) (ind_le x)
    exact ⟨k, hk, hks, by simpa using hk1⟩
  have noThird : ∀ x ∈ S, sym x p = a → ∀ k k', k < 4 → k' < 4 → k ≠ s → k' ≠ s → k ≠ k' →
      sym x (ρ k) = o k → sym x (ρ k') = o k' → False := by
    intro x hx hxa k k' hk hk' hks hk's hkk' e1 e2
    have := sum4_ge3 (g := fun k => if sym x (ρ k) = o k then 1 else 0) hs hk hk' (Ne.symm hks)
      (Ne.symm hk's) hkk' (by simp [allS x hx hxa]) (by simp [e1]) (by simp [e2])
    rw [c4 x hx hxa] at this; omega
  -- the strings `X k`
  have exX : ∀ k, ∃ x : Str, k < 4 → k ≠ s → x ∈ S ∧ sym x p = a ∧ sym x (ρ k) = o k := by
    intro k
    by_cases hk : k < 4 ∧ k ≠ s
    · have e2 := cntS k hk.1; simp only [hk.2, ite_false] at e2
      rw [cnt2_eq] at e2
      obtain ⟨x, hx, hxf⟩ := countP_pos_mem (show 0 < S.countP (fun x => decide (sym x p = a) &&
        decide (sym x (ρ k) = o k)) by omega)
      simp at hxf
      exact ⟨x, fun _ _ => ⟨hx, hxf.1, hxf.2⟩⟩
    · exact ⟨[], fun h1 h2 => absurd ⟨h1, h2⟩ hk⟩
  obtain ⟨X, hX⟩ := Classical.axiomOfChoice exX
  -- the symbols at `q1`
  have showsE : ∀ x ∈ S, sym x p = a → sym x q1 = e 0 ∨ sym x q1 = e 1 ∨ sym x q1 = e 2 := by
    intro x hx hxa
    have d1 : ∀ y : Str, ¬ (decide (sym y q1 = e 0) = true ∧
        (decide (sym y q1 = e 1) || decide (sym y q1 = e 2)) = true) := by
      intro y ⟨h1, h2⟩; simp at h1 h2; rcases h2 with h2 | h2 <;> rw [h1] at h2 <;> omega
    have d2 : ∀ y : Str, ¬ (decide (sym y q1 = e 1) = true ∧ decide (sym y q1 = e 2) = true) := by
      intro y ⟨h1, h2⟩; simp at h1 h2; rw [h1] at h2; omega
    have e := countP_or_disj (fun x => decide (sym x p = a)) (fun y => decide (sym y q1 = e 0))
      (fun y => decide (sym y q1 = e 1) || decide (sym y q1 = e 2)) S d1
    rw [countP_or_disj (fun x => decide (sym x p = a)) _ _ S d2] at e
    have f0 := c1 0 (by omega); have f1 := c1 1 (by omega); have f2 := c1 2 (by omega)
    rw [cnt2_eq] at f0 f1 f2
    rw [f0, f1, f2] at e
    have e' := e.trans (show 1 + (1 + 1) = S.countP (fun x => decide (sym x p = a)) by omega)
    have := countP_eq_imp _ _ S e' x hx (by simp [hxa])
    simp at this; exact this
  refine ⟨s, X, c, hs, ?_, fun k hk hks => hc k hk hks, ?_, ?_⟩
  · intro k hk hks
    obtain ⟨hx, hxa, hxo⟩ := hX k hk hks
    refine ⟨hx, hxa, hxo, allS _ hx hxa, fun k' hk' hk's hk'k => ?_, showsE _ hx hxa⟩
    rcases twoSyms k' hk' hk's _ hx hxa with e | e
    · exact (noThird _ hx hxa k k' hk hk' hks hk's (Ne.symm hk'k) hxo e).elim
    · exact e
  · intro x hx hxa
    obtain ⟨k, hk, hks, hxo⟩ := oneMore x hx hxa
    refine ⟨k, hk, hks, ?_⟩
    obtain ⟨hX1, hX2, hX3⟩ := hX k hk hks
    have e2 := cntS k hk; simp only [hks, ite_false] at e2
    exact countP_one_unique e2 hx hX1 (by simp [hxa, hxo]) (by simp [hX2, hX3])
  · intro k k' hk hk' hks hk's eq
    obtain ⟨hX1, hX2, hX3⟩ := hX k hk hks
    obtain ⟨hY1, hY2, hY3⟩ := hX k' hk' hk's
    have same : X k = X k' := by
      rcases showsE _ hX1 hX2 with e0 | e0 | e0
      · exact countP_one_unique (c1 0 (by omega)) hX1 hY1 (by simp [hX2, e0]) (by simp [hY2, ← eq, e0])
      · exact countP_one_unique (c1 1 (by omega)) hX1 hY1 (by simp [hX2, e0]) (by simp [hY2, ← eq, e0])
      · exact countP_one_unique (c1 2 (by omega)) hX1 hY1 (by simp [hX2, e0]) (by simp [hY2, ← eq, e0])
    apply Classical.byContradiction; intro hne
    rw [← same] at hY3
    exact noThird _ hX1 hX2 k k' hk hk' hks hk's hne hX3 hY3

/-! ## Lemma 12 -/

/-- What Lemma 10 (c) says at `p`. -/
def L10c (n : Nat) (S : List Str) (p : Nat) : Prop :=
  5 ≤ numF S p n 3 →
  ∃ q1 ρ, Roles p q1 ρ ∧ ∃ e o : Nat → Nat, (e 0 ≠ e 1 ∧ e 0 ≠ e 2 ∧ e 1 ≠ e 2) ∧
    (∀ a, a < n → freq S p a = 3 → ∀ i, i < 3 → cnt2 S p a q1 (e i) = 1) ∧
    (∀ a, a < n → freq S p a = 3 → ∀ k, k < 4 →
      (cnt2 S p a (ρ k) (o k) = 1 ∨ cnt2 S p a (ρ k) (o k) = 3) ∧
      ∀ c, c ≠ o k → cnt2 S p a (ρ k) c = 0 ∨ cnt2 S p a (ρ k) c = 2) ∧
    (∀ x ∈ S, freq S p (sym x p) = 3 →
      sumTo (fun k => if sym x (ρ k) = o k then 1 else 0) 4 = 2) ∧
    (∀ a b, a < n → b < n → freq S p a = 3 → freq S p b = 3 → a ≠ b → ∀ k, k < 4 →
      ∀ c, c ≠ o k → cnt2 S p a (ρ k) c = 0 ∨ cnt2 S p b (ρ k) c = 0)

/-- The conclusion of Lemma 12 at `p`: place 1 is `q1`, places 2, 3, 4 are `ρ k` for `k ≠ s`, and
place 5 is `ρ s`. The classes of `T` consist of strings `(a; E k, …)` with their single `o` at
`ρ k`, and every other string satisfies the parity conditions `par` and the condition `hM`. -/
structure Shape (n : Nat) (S : List Str) (p q1 : Nat) (ρ : Nat → Nat) (s : Nat) (T : List Nat)
    (E o : Nat → Nat) (ps : Nat → Nat → Nat) : Prop where
  roles : Roles p q1 ρ
  hs : s < 4
  hT : T.Nodup
  hT4 : 4 ≤ T.length
  hTf : ∀ a ∈ T, a < n ∧ freq S p a = 3
  hE : ∀ k k', k < 4 → k' < 4 → k ≠ s → k' ≠ s → E k = E k' → k = k'
  cls : ∀ a ∈ T, ∀ k, k < 4 → k ≠ s → ∃ x ∈ S, sym x p = a ∧ sym x q1 = E k ∧
    sym x (ρ k) = o k ∧ sym x (ρ s) = o s ∧ ∀ k', k' < 4 → k' ≠ s → k' ≠ k → sym x (ρ k') = ps a k'
  hps : ∀ a ∈ T, ∀ k, k < 4 → k ≠ s → ps a k ≠ o k
  hpsd : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ k, k < 4 → k ≠ s → ps a k ≠ ps b k
  par : ∀ y ∈ S, sym y p ∉ T → ∀ k, k < 4 → k ≠ s →
    ((if sym y q1 = E k then 1 else 0) + (if sym y (ρ k) = o k then 1 else 0) +
      (if sym y (ρ s) = o s then 1 else 0)) % 2 = 1
  hM : ∀ y ∈ S, sym y p ∉ T → ∀ a ∈ T,
    (∀ k, k < 4 → k ≠ s → sym y (ρ k) ≠ ps a k) ∨ (∀ k, k < 4 → k ≠ s → sym y (ρ k) = ps a k)

theorem avoid3 (e0 e1 e2 : Nat) : ∃ c, c < 4 ∧ c ≠ e0 ∧ c ≠ e1 ∧ c ≠ e2 := by
  by_cases h0 : 0 ≠ e0 ∧ 0 ≠ e1 ∧ 0 ≠ e2
  · exact ⟨0, by omega, h0⟩
  by_cases h1 : 1 ≠ e0 ∧ 1 ≠ e1 ∧ 1 ≠ e2
  · exact ⟨1, by omega, h1⟩
  by_cases h2 : 2 ≠ e0 ∧ 2 ≠ e1 ∧ 2 ≠ e2
  · exact ⟨2, by omega, h2⟩
  exact ⟨3, by omega, by omega, by omega, by omega⟩

theorem avoid4 (e0 e1 e2 e3 : Nat) : ∃ c, c < 5 ∧ c ≠ e0 ∧ c ≠ e1 ∧ c ≠ e2 ∧ c ≠ e3 := by
  by_cases h0 : 0 ≠ e0 ∧ 0 ≠ e1 ∧ 0 ≠ e2 ∧ 0 ≠ e3
  · exact ⟨0, by omega, h0⟩
  by_cases h1 : 1 ≠ e0 ∧ 1 ≠ e1 ∧ 1 ≠ e2 ∧ 1 ≠ e3
  · exact ⟨1, by omega, h1⟩
  by_cases h2 : 2 ≠ e0 ∧ 2 ≠ e1 ∧ 2 ≠ e2 ∧ 2 ≠ e3
  · exact ⟨2, by omega, h2⟩
  by_cases h3 : 3 ≠ e0 ∧ 3 ≠ e1 ∧ 3 ≠ e2 ∧ 3 ≠ e3
  · exact ⟨3, by omega, h3⟩
  exact ⟨4, by omega, by omega, by omega, by omega, by omega⟩

theorem avoid5 (e0 e1 e2 e3 e4 : Nat) :
    ∃ c, c < 6 ∧ c ≠ e0 ∧ c ≠ e1 ∧ c ≠ e2 ∧ c ≠ e3 ∧ c ≠ e4 := by
  by_cases h0 : 0 ≠ e0 ∧ 0 ≠ e1 ∧ 0 ≠ e2 ∧ 0 ≠ e3 ∧ 0 ≠ e4
  · exact ⟨0, by omega, h0⟩
  by_cases h1 : 1 ≠ e0 ∧ 1 ≠ e1 ∧ 1 ≠ e2 ∧ 1 ≠ e3 ∧ 1 ≠ e4
  · exact ⟨1, by omega, h1⟩
  by_cases h2 : 2 ≠ e0 ∧ 2 ≠ e1 ∧ 2 ≠ e2 ∧ 2 ≠ e3 ∧ 2 ≠ e4
  · exact ⟨2, by omega, h2⟩
  by_cases h3 : 3 ≠ e0 ∧ 3 ≠ e1 ∧ 3 ≠ e2 ∧ 3 ≠ e3 ∧ 3 ≠ e4
  · exact ⟨3, by omega, h3⟩
  by_cases h4 : 4 ≠ e0 ∧ 4 ≠ e1 ∧ 4 ≠ e2 ∧ 4 ≠ e3 ∧ 4 ≠ e4
  · exact ⟨4, by omega, h4⟩
  exact ⟨5, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- `numF` counts the members of a filtered list. -/
theorem numF_eq (S : List Str) (p n k : Nat) :
    numF S p n k = ((List.range n).filter fun a => freq S p a = k).length := by
  unfold numF
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [sumTo, ih, List.range_succ, List.filter_append, List.length_append]
    by_cases e : freq S p m = k <;> simp [e]

/-- The agreement of a string `z` with the string of a class whose single `o` is at `ρ k`. -/
theorem agr_X {p q1 : Nat} {ρ : Nat → Nat} (R : Roles p q1 ρ) {o c : Nat → Nat} {sa k : Nat}
    (hsa : sa < 4) (hk : k < 4) (hks : k ≠ sa) {x z : Str} (h1 : sym x (ρ k) = o k)
    (h2 : sym x (ρ sa) = o sa) (h3 : ∀ k', k' < 4 → k' ≠ sa → k' ≠ k → sym x (ρ k') = c k') :
    agr z x = (if sym z p = sym x p then 1 else 0) + (if sym z q1 = sym x q1 then 1 else 0) +
      (if sym z (ρ sa) = o sa then 1 else 0) + (if sym z (ρ k) = o k then 1 else 0) +
      sumTo (fun j => if j = sa ∨ j = k then 0 else if sym z (ρ j) = c j then 1 else 0) 4 := by
  rw [agr_roles R]
  have t : ∀ j, j < 4 → (if sym z (ρ j) = sym x (ρ j) then 1 else 0) =
      (if j = sa then (if sym z (ρ sa) = o sa then 1 else 0) else 0) +
      (if j = k then (if sym z (ρ k) = o k then 1 else 0) else 0) +
      (if j = sa ∨ j = k then 0 else if sym z (ρ j) = c j then 1 else 0) := by
    intro j hj
    by_cases e1 : j = sa
    · subst e1; simp [hks.symm, h2]
    · by_cases e2 : j = k
      · subst e2; simp [e1, h1]
      · simp [e1, e2, h3 j hj e1 e2]
  have t0 := t 0 (by omega); have t1 := t 1 (by omega)
  have t2 := t 2 (by omega); have t3 := t 3 (by omega)
  simp only [sumTo]
  rw [t0, t1, t2, t3]
  rcases (by omega : sa = 0 ∨ sa = 1 ∨ sa = 2 ∨ sa = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
    simp at hks ⊢ <;> omega

theorem sum4_skip2 (g : Nat → Nat) {sa k j j' : Nat} (hsa : sa < 4) (hk : k < 4) (hj : j < 4)
    (hj' : j' < 4) (d1 : sa ≠ k) (d2 : j ≠ sa) (d3 : j ≠ k) (d4 : j' ≠ sa) (d5 : j' ≠ k)
    (d6 : j ≠ j') : sumTo (fun i => if i = sa ∨ i = k then 0 else g i) 4 = g j + g j' := by
  simp only [sumTo]
  rcases (by omega : sa = 0 ∨ sa = 1 ∨ sa = 2 ∨ sa = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : j' = 0 ∨ j' = 1 ∨ j' = 2 ∨ j' = 3) with rfl | rfl | rfl | rfl <;>
    simp at d1 d2 d3 d4 d5 d6 ⊢ <;> omega

theorem length_filter_ge {L : List Nat} (P : Nat → Bool) (hnd : L.Nodup)
    (h1 : ∀ a ∈ L, ∀ b ∈ L, P a = false → P b = false → a = b) :
    L.length ≤ (L.filter P).length + 1 := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx : x ∉ L := (List.nodup_cons.1 hnd).1
    have ih' := ih (List.nodup_cons.1 hnd).2 fun a ha b hb => h1 a (by simp [ha]) b (by simp [hb])
    cases hP : P x
    · have all : ∀ y ∈ L, P y = true := by
        intro y hy
        cases hy' : P y
        · have := h1 x (by simp) y (by simp [hy]) hP hy'
          subst this; exact absurd hy hx
        · rfl
      have : L.filter P = L := List.filter_eq_self.2 all
      simp [hP, this]
    · simp [List.filter_cons, hP]; omega

theorem lt_three_other' (a b : Nat) : ∃ c, c < 4 ∧ c ≠ a ∧ c ≠ b := by
  obtain ⟨c, hc, h1, h2⟩ := lt_three_other a b; exact ⟨c, by omega, h1, h2⟩

theorem ind_le_one (b : Prop) [Decidable b] : (if b then 1 else 0) ≤ 1 := by split <;> omega

set_option maxHeartbeats 4000000 in
/-- **Lemma 12.** Let `p` have no private symbol. Then the strings look as `Shape` describes. -/
theorem lemma12 {n : Nat} {S : List Str} (h : OddSet n 6 S) (hn : n % 4 = 2) (hn10 : 10 ≤ n)
    (hS : S.length = 6 * (n - 2)) {p : Nat}
    (h5 : 5 ≤ numF S p n 3) (hc : L10c n S p) :
    ∃ q1 ρ s T E o ps, Shape n S p q1 ρ s T E o ps := by
  obtain ⟨q1, ρ, R, e, o, he, c1, c2, c4, c5⟩ := hc h5
  have hn6 : 6 ≤ n := by omega
  -- descriptions of all classes of three strings
  have D : ∀ a, ∃ t : Nat × (Nat → Str) × (Nat → Nat), a < n ∧ freq S p a = 3 →
      Desc S p q1 ρ e o a t.1 t.2.1 t.2.2 := by
    intro a
    by_cases ha : a < n ∧ freq S p a = 3
    · obtain ⟨s, X, c, hd⟩ := class3_desc he ha.2 (c1 a ha.1 ha.2) (c2 a ha.1 ha.2)
        (fun x hx hxa => c4 x hx (by rw [hxa]; exact ha.2))
      exact ⟨(s, X, c), fun _ => hd⟩
    · exact ⟨(0, fun _ => [], fun _ => 0), fun h' => absurd h' ha⟩
  obtain ⟨F, hF⟩ := Classical.axiomOfChoice D
  -- the pair symbols of different classes differ
  have hpairs : ∀ a b, a < n → freq S p a = 3 → b < n → freq S p b = 3 → a ≠ b → ∀ k, k < 4 →
      k ≠ (F a).1 → k ≠ (F b).1 → (F a).2.2 k ≠ (F b).2.2 k := by
    intro a b ha fa hb fb hab k hk hka hkb e'
    have da := (hF a ⟨ha, fa⟩).2.2.1 k hk hka
    have db := (hF b ⟨hb, fb⟩).2.2.1 k hk hkb
    rcases c5 a b ha hb fa fb hab k hk _ da.1 with z | z
    · omega
    · rw [e'] at z; omega
  -- a string `y` with a symbol other than `e 0, e 1, e 2` at `q1`
  obtain ⟨d1, hd1, d1a, d1b, d1c⟩ := avoid3 (e 0) (e 1) (e 2)
  obtain ⟨d2, hd2, d2a, d2b, d2c, d2d⟩ := avoid4 (e 0) (e 1) (e 2) d1
  obtain ⟨d3, hd3, d3a, d3b, d3c, d3d, d3e⟩ := avoid5 (e 0) (e 1) (e 2) d1 d2
  have : ∃ d, (d = d1 ∨ d = d2 ∨ d = d3) ∧ freq S q1 d ≠ 0 := by
    by_cases f1 : freq S q1 d1 = 0
    · by_cases f2 : freq S q1 d2 = 0
      · exact ⟨d3, by simp, unused_two h hn hn6 hS R.hq1 (by omega) (by omega) (by omega)
          (Ne.symm d2d) (Ne.symm d3d) (Ne.symm d3e) f1 f2⟩
      · exact ⟨d2, by simp, f2⟩
    · exact ⟨d1, by simp, f1⟩
  obtain ⟨d, hd, fd⟩ := this
  obtain ⟨y, hy, hyd⟩ := countP_pos_mem (show 0 < S.countP fun x => decide (sym x q1 = d) by
    rw [← freq_eq_countP]; omega)
  simp only [decide_eq_true_eq] at hyd
  have hye : sym y q1 ≠ e 0 ∧ sym y q1 ≠ e 1 ∧ sym y q1 ≠ e 2 := by
    rw [hyd]; rcases hd with rfl | rfl | rfl <;> omega
  -- `y` is in none of these classes
  have hyp : ∀ a, a < n → freq S p a = 3 → sym y p ≠ a := by
    intro a ha fa e'
    obtain ⟨k, hk, hks, rfl⟩ := (hF a ⟨ha, fa⟩).2.2.2.1 y hy e'
    rcases ((hF a ⟨ha, fa⟩).2.1 k hk hks).2.2.2.2.2 with e0 | e0 | e0 <;> omega
  -- the agreements of `y` with the strings of a class
  have agrY : ∀ a, a < n → freq S p a = 3 → ∀ k, k < 4 → k ≠ (F a).1 →
      ((if sym y (ρ (F a).1) = o (F a).1 then 1 else 0) + (if sym y (ρ k) = o k then 1 else 0) +
        sumTo (fun j => if j = (F a).1 ∨ j = k then 0 else
          if sym y (ρ j) = (F a).2.2 j then 1 else 0) 4) % 2 = 1 := by
    intro a ha fa k hk hks
    have dA := hF a ⟨ha, fa⟩
    obtain ⟨hx, hxp, hx1, hx2, hx3, hxq⟩ := dA.2.1 k hk hks
    have hne : y ≠ (F a).2.1 k := fun e' => hyp a ha fa (by rw [e', hxp])
    have ao := agr_odd h hy hx hne
    rw [agr_X R dA.1 hk hks hx1 hx2 hx3] at ao
    have q1ne : ¬ (sym y q1 = sym ((F a).2.1 k) q1) := by
      rcases hxq with e0 | e0 | e0 <;> rw [e0] <;> omega
    simp only [hxp, hyp a ha fa, q1ne, ite_false] at ao
    omega
  -- Claim A: if `y` shows none of the pair symbols of a class, `y` shows `o` at `ρ k` exactly
  -- when the class does not show `o` three times there
  have claimA : ∀ a, a < n → freq S p a = 3 →
      (∀ j, j < 4 → j ≠ (F a).1 → sym y (ρ j) ≠ (F a).2.2 j) →
      ∀ k, k < 4 → k ≠ (F a).1 →
        (if sym y (ρ (F a).1) = o (F a).1 then 1 else 0) + (if sym y (ρ k) = o k then 1 else 0) = 1 := by
    intro a ha fa hN k hk hks
    have := agrY a ha fa k hk hks
    rw [sumTo_zero _ 4 fun j hj => by
      by_cases e1 : j = (F a).1 ∨ j = k
      · simp [e1]
      · simp only [e1, ite_false]
        have : ¬ j = (F a).1 := fun e' => e1 (Or.inl e')
        simp [hN j hj this]] at this
    have := ind_le_one (sym y (ρ (F a).1) = o (F a).1)
    have := ind_le_one (sym y (ρ k) = o k)
    omega
  -- two such classes show `o` three times at the same place
  have det : ∀ a b, a < n → freq S p a = 3 → b < n → freq S p b = 3 →
      (∀ j, j < 4 → j ≠ (F a).1 → sym y (ρ j) ≠ (F a).2.2 j) →
      (∀ j, j < 4 → j ≠ (F b).1 → sym y (ρ j) ≠ (F b).2.2 j) → (F a).1 = (F b).1 := by
    intro a b ha fa hb fb hNa hNb
    apply Classical.byContradiction; intro hne
    have hsa := (hF a ⟨ha, fa⟩).1
    have hsb := (hF b ⟨hb, fb⟩).1
    obtain ⟨k, hk, hka, hkb⟩ := lt_three_other' (F a).1 (F b).1
    have e1 := claimA a ha fa hNa (F b).1 hsb (Ne.symm hne)
    have e2 := claimA a ha fa hNa k hk hka
    have e3 := claimA b hb fb hNb k hk hkb
    omega
  -- Claim B: there is such a class
  have hL3 := numF_eq S p n 3
  rw [hL3] at h5
  have memL3 : ∀ a ∈ (List.range n).filter (fun a => decide (freq S p a = 3)),
      a < n ∧ freq S p a = 3 := by
    intro a ha; rw [List.mem_filter, List.mem_range] at ha; simpa using ha
  have ndL3 : ((List.range n).filter fun a => decide (freq S p a = 3)).Nodup :=
    List.nodup_range.filter _
  have claimB : ∃ a0, a0 < n ∧ freq S p a0 = 3 ∧
      ∀ j, j < 4 → j ≠ (F a0).1 → sym y (ρ j) ≠ (F a0).2.2 j := by
    apply Classical.byContradiction; intro hno
    have wit : ∀ a, a < n → freq S p a = 3 → ∃ j, j < 4 ∧ j ≠ (F a).1 ∧ sym y (ρ j) = (F a).2.2 j := by
      intro a ha fa
      apply Classical.byContradiction; intro hw
      exact hno ⟨a, ha, fa, fun j hj hjs e' => hw ⟨j, hj, hjs, e'⟩⟩
    have dist2 : ∀ a b, a < n → freq S p a = 3 → b < n → freq S p b = 3 → a ≠ b → ∀ j, j < 4 →
        j ≠ (F a).1 → j ≠ (F b).1 → sym y (ρ j) = (F a).2.2 j → sym y (ρ j) = (F b).2.2 j → False :=
      fun a b ha fa hb fb hab j hj hja hjb e1 e2 => hpairs a b ha fa hb fb hab j hj hja hjb (e1 ▸ e2)
    revert h5 memL3 ndL3
    generalize (List.range n).filter (fun a => decide (freq S p a = 3)) = L
    intro h5 memL3 ndL3
    match L, h5, memL3, ndL3 with
    | a0 :: a1 :: a2 :: a3 :: a4 :: _, _, memL3, ndL3 =>
      simp only [List.nodup_cons, List.mem_cons, not_or] at ndL3
      obtain ⟨⟨a01, a02, a03, a04, -⟩, ⟨a12, a13, a14, -⟩, ⟨a23, a24, -⟩, ⟨a34, -⟩, -⟩ := ndL3
      obtain ⟨h0, h1⟩ := memL3 a0 (by simp)
      obtain ⟨h2, h3⟩ := memL3 a1 (by simp)
      obtain ⟨h4, h5⟩ := memL3 a2 (by simp)
      obtain ⟨h6, h7⟩ := memL3 a3 (by simp)
      obtain ⟨h8, h9⟩ := memL3 a4 (by simp)
      obtain ⟨j0, j0l, j0s, j0e⟩ := wit a0 h0 h1
      obtain ⟨j1, j1l, j1s, j1e⟩ := wit a1 h2 h3
      obtain ⟨j2, j2l, j2s, j2e⟩ := wit a2 h4 h5
      obtain ⟨j3, j3l, j3s, j3e⟩ := wit a3 h6 h7
      obtain ⟨j4, j4l, j4s, j4e⟩ := wit a4 h8 h9
      have n01 : j0 ≠ j1 := fun e' => dist2 a0 a1 h0 h1 h2 h3 a01 j0 j0l j0s (e' ▸ j1s) j0e (e' ▸ j1e)
      have n02 : j0 ≠ j2 := fun e' => dist2 a0 a2 h0 h1 h4 h5 a02 j0 j0l j0s (e' ▸ j2s) j0e (e' ▸ j2e)
      have n03 : j0 ≠ j3 := fun e' => dist2 a0 a3 h0 h1 h6 h7 a03 j0 j0l j0s (e' ▸ j3s) j0e (e' ▸ j3e)
      have n04 : j0 ≠ j4 := fun e' => dist2 a0 a4 h0 h1 h8 h9 a04 j0 j0l j0s (e' ▸ j4s) j0e (e' ▸ j4e)
      have n12 : j1 ≠ j2 := fun e' => dist2 a1 a2 h2 h3 h4 h5 a12 j1 j1l j1s (e' ▸ j2s) j1e (e' ▸ j2e)
      have n13 : j1 ≠ j3 := fun e' => dist2 a1 a3 h2 h3 h6 h7 a13 j1 j1l j1s (e' ▸ j3s) j1e (e' ▸ j3e)
      have n14 : j1 ≠ j4 := fun e' => dist2 a1 a4 h2 h3 h8 h9 a14 j1 j1l j1s (e' ▸ j4s) j1e (e' ▸ j4e)
      have n23 : j2 ≠ j3 := fun e' => dist2 a2 a3 h4 h5 h6 h7 a23 j2 j2l j2s (e' ▸ j3s) j2e (e' ▸ j3e)
      have n24 : j2 ≠ j4 := fun e' => dist2 a2 a4 h4 h5 h8 h9 a24 j2 j2l j2s (e' ▸ j4s) j2e (e' ▸ j4e)
      have n34 : j3 ≠ j4 := fun e' => dist2 a3 a4 h6 h7 h8 h9 a34 j3 j3l j3s (e' ▸ j4s) j3e (e' ▸ j4e)
      omega
  obtain ⟨a0, ha0, fa0, hN0⟩ := claimB
  have hs : (F a0).1 < 4 := (hF a0 ⟨ha0, fa0⟩).1
  -- Claim D: at most one class shows `o` three times somewhere else
  have claimD : ∀ a b, a < n → freq S p a = 3 → b < n → freq S p b = 3 →
      (F a).1 ≠ (F a0).1 → (F b).1 ≠ (F a0).1 → a = b := by
    intro a b ha fa hb fb hsa hsb
    apply Classical.byContradiction; intro hab
    have dA := hF a ⟨ha, fa⟩
    have dB := hF b ⟨hb, fb⟩
    -- neither class is avoided by `y`
    have wit : ∀ c, c < n → freq S p c = 3 → (F c).1 ≠ (F a0).1 →
        ∃ j, j < 4 ∧ j ≠ (F c).1 ∧ sym y (ρ j) = (F c).2.2 j := by
      intro c hc fc hsc
      apply Classical.byContradiction; intro hw
      exact hsc (det c a0 hc fc ha0 fa0 (fun j hj hjs e' => hw ⟨j, hj, hjs, e'⟩) hN0)
    obtain ⟨ja, jal, jas, jae⟩ := wit a ha fa hsa
    obtain ⟨jb, jbl, jbs, jbe⟩ := wit b hb fb hsb
    have zA : sym y (ρ ja) ≠ o ja := by rw [jae]; exact (dA.2.2.1 ja jal jas).1
    have zB : sym y (ρ jb) ≠ o jb := by rw [jbe]; exact (dB.2.2.1 jb jbl jbs).1
    by_cases hZ : sym y (ρ (F a0).1) = o (F a0).1
    · -- `y` shows `o` only at place `ρ s`
      have zk : ∀ k, k < 4 → k ≠ (F a0).1 → sym y (ρ k) ≠ o k := by
        intro k hk hks
        have := claimA a0 ha0 fa0 hN0 k hk hks
        simp only [hZ, ite_true] at this
        intro e'; simp [e'] at this
      -- the class has its pair symbols at both places other than `ρ s` and its own
      have both : ∀ c, c < n → freq S p c = 3 → (F c).1 ≠ (F a0).1 →
          ∀ j, j < 4 → j ≠ (F c).1 → j ≠ (F a0).1 → sym y (ρ j) = (F c).2.2 j := by
        intro c hc fc hsc j hj hjc hjs
        have dC := hF c ⟨hc, fc⟩
        have hsc4 : (F c).1 < 4 := dC.1
        obtain ⟨jc, jcl, jcs, jce⟩ := wit c hc fc hsc
        have jcs' : jc ≠ (F a0).1 := by
          intro e'; subst e'; rw [jce] at hZ; exact (dC.2.2.1 _ jcl jcs).1 hZ
        obtain ⟨j', hj', hj'c, hj's, hj'j⟩ := avoid3 (F c).1 (F a0).1 j
        have := agrY c hc fc (F a0).1 hs (Ne.symm hsc)
        rw [sum4_skip2 _ dC.1 hs hj hj' hsc hjc hjs hj'c hj's (Ne.symm hj'j)] at this
        have z1 : ¬ (sym y (ρ (F c).1) = o (F c).1) := zk _ dC.1 hsc
        simp only [z1, hZ, ite_false, ite_true] at this
        have i1 := ind_le_one (sym y (ρ j) = (F c).2.2 j)
        have i2 := ind_le_one (sym y (ρ j') = (F c).2.2 j')
        have one : jc = j ∨ jc = j' := by omega
        rcases one with rfl | rfl
        · simp [jce]
        · simp only [jce, ite_true] at this
          by_cases e' : sym y (ρ j) = (F c).2.2 j
          · exact e'
          · simp [e'] at this
      obtain ⟨j, hj, hja, hjb, hjs⟩ := avoid3 (F a).1 (F b).1 (F a0).1
      exact hpairs a b ha fa hb fb hab j hj hja hjb
        ((both a ha fa hsa j hj hja hjs).symm.trans (both b hb fb hsb j hj hjb hjs))
    · -- `y` shows `o` at all places but `ρ s`
      have zk : ∀ k, k < 4 → k ≠ (F a0).1 → sym y (ρ k) = o k := by
        intro k hk hks
        have := claimA a0 ha0 fa0 hN0 k hk hks
        simp only [hZ, ite_false] at this
        by_cases e' : sym y (ρ k) = o k
        · exact e'
        · simp [e'] at this
      have jas' : ja = (F a0).1 := by
        apply Classical.byContradiction; intro hne; exact zA (zk ja jal hne)
      have jbs' : jb = (F a0).1 := by
        apply Classical.byContradiction; intro hne; exact zB (zk jb jbl hne)
      have e1 : sym y (ρ (F a0).1) = (F a).2.2 (F a0).1 := jas' ▸ jae
      have e2 : sym y (ρ (F a0).1) = (F b).2.2 (F a0).1 := jbs' ▸ jbe
      exact hpairs a b ha fa hb fb hab (F a0).1 hs (Ne.symm hsa) (Ne.symm hsb) (e1.symm.trans e2)
  -- the classes that show `o` three times at `ρ s`
  have hT4 : 4 ≤ (((List.range n).filter fun a => decide (freq S p a = 3)).filter
      fun a => decide ((F a).1 = (F a0).1)).length := by
    have := length_filter_ge (fun a => decide ((F a).1 = (F a0).1)) ndL3 fun a ha b hb hPa hPb =>
      claimD a b (memL3 a ha).1 (memL3 a ha).2 (memL3 b hb).1 (memL3 b hb).2
        (by simpa using hPa) (by simpa using hPb)
    omega
  have ndT : (((List.range n).filter fun a => decide (freq S p a = 3)).filter
      fun a => decide ((F a).1 = (F a0).1)).Nodup := ndL3.filter _
  have memT : ∀ a ∈ (((List.range n).filter fun a => decide (freq S p a = 3)).filter
      fun a => decide ((F a).1 = (F a0).1)), a < n ∧ freq S p a = 3 ∧ (F a).1 = (F a0).1 := by
    intro a ha
    rw [List.mem_filter] at ha
    exact ⟨(memL3 a ha.1).1, (memL3 a ha.1).2, by simpa using ha.2⟩
  generalize (((List.range n).filter fun a => decide (freq S p a = 3)).filter
      fun a => decide ((F a).1 = (F a0).1)) = T at hT4 ndT memT
  obtain ⟨astar, Trest, hTeq⟩ : ∃ astar Trest, T = astar :: Trest := by
    match T, hT4 with
    | a :: r, _ => exact ⟨a, r, rfl⟩
  have hastar : astar ∈ T := by rw [hTeq]; simp
  obtain ⟨hsn, fsn, ssn⟩ := memT astar hastar
  have dS := hF astar ⟨hsn, fsn⟩
  -- Claim E: all these classes show the same symbol at `q1` in their strings with `o` at `ρ k`
  have claimE : ∀ b ∈ T, ∀ k, k < 4 → k ≠ (F a0).1 →
      sym ((F b).2.1 k) q1 = sym ((F astar).2.1 k) q1 := by
    intro b hb k hk hks
    obtain ⟨hbn, fbn, sbn⟩ := memT b hb
    by_cases e' : b = astar
    · rw [e']
    have dB := hF b ⟨hbn, fbn⟩
    obtain ⟨hx, hxp, hx1, hx2, hx3, -⟩ := dS.2.1 k hk (ssn ▸ hks)
    obtain ⟨hz, hzp, hz1, hz2, hz3, -⟩ := dB.2.1 k hk (sbn ▸ hks)
    have hne : (F b).2.1 k ≠ (F astar).2.1 k := fun e2 => e' (by rw [← hzp, e2, hxp])
    have ao := agr_odd h hz hx hne
    rw [agr_X R dS.1 hk (ssn ▸ hks) hx1 hx2 hx3] at ao
    rw [sumTo_zero _ 4 fun j hj => by
      by_cases e1 : j = (F astar).1 ∨ j = k
      · simp [e1]
      · simp only [e1, ite_false]
        have j1 : j ≠ (F b).1 := by rw [sbn, ← ssn]; exact fun e2 => e1 (Or.inl e2)
        have j2 : j ≠ k := fun e2 => e1 (Or.inr e2)
        have j3 : j ≠ (F astar).1 := fun e2 => e1 (Or.inl e2)
        rw [hz3 j hj j1 j2]
        simp [hpairs b astar hbn fbn hsn fsn e' j hj j1 j3]] at ao
    rw [hzp, hxp] at ao
    rw [sbn, ← ssn] at hz2
    simp only [e', ite_false, hz2, hz1, ite_true] at ao
    by_cases eq : sym ((F b).2.1 k) q1 = sym ((F astar).2.1 k) q1
    · exact eq
    · simp [eq] at ao
  -- the strings outside these classes
  have agrO : ∀ y' ∈ S, sym y' p ∉ T → ∀ a ∈ T, ∀ k, k < 4 → k ≠ (F a0).1 →
      ((if sym y' q1 = sym ((F astar).2.1 k) q1 then 1 else 0) +
        (if sym y' (ρ (F a0).1) = o (F a0).1 then 1 else 0) + (if sym y' (ρ k) = o k then 1 else 0) +
        sumTo (fun j => if j = (F a0).1 ∨ j = k then 0 else
          if sym y' (ρ j) = (F a).2.2 j then 1 else 0) 4) % 2 = 1 := by
    intro y' hy' hyT a ha k hk hks
    obtain ⟨han, fan, san⟩ := memT a ha
    have dA := hF a ⟨han, fan⟩
    obtain ⟨hx, hxp, hx1, hx2, hx3, -⟩ := dA.2.1 k hk (san ▸ hks)
    have hne : y' ≠ (F a).2.1 k := fun e' => hyT (by rw [e', hxp]; exact ha)
    have ao := agr_odd h hy' hx hne
    rw [agr_X R dA.1 hk (san ▸ hks) hx1 hx2 hx3, claimE a ha k hk hks, hxp, san] at ao
    have : ¬ (sym y' p = a) := fun e' => hyT (e' ▸ ha)
    simp only [this, ite_false, Nat.zero_add] at ao
    omega
  have twoSum : ∀ y' ∈ S, sym y' p ∉ T → ∀ a ∈ T, ∀ k, k < 4 → k ≠ (F a0).1 →
      ∀ j j', j < 4 → j' < 4 → j ≠ (F a0).1 → j ≠ k → j' ≠ (F a0).1 → j' ≠ k → j ≠ j' →
      sumTo (fun i => if i = (F a0).1 ∨ i = k then 0 else
        if sym y' (ρ i) = (F a).2.2 i then 1 else 0) 4 =
      (if sym y' (ρ j) = (F a).2.2 j then 1 else 0) + (if sym y' (ρ j') = (F a).2.2 j' then 1 else 0) :=
    fun y' _ _ a _ k hk hks j j' hj hj' d2 d3 d4 d5 d6 =>
      sum4_skip2 (fun i => if sym y' (ρ i) = (F a).2.2 i then 1 else 0) hs hk hj hj' (Ne.symm hks)
        d2 d3 d4 d5 d6
  -- the three places other than `ρ s`
  obtain ⟨j1, hj1, j1s, -⟩ := lt_three_other' (F a0).1 (F a0).1
  obtain ⟨j2, hj2, j2s, j21⟩ := lt_three_other' (F a0).1 j1
  obtain ⟨j3, hj3, j3s, j31, j32⟩ := avoid3 (F a0).1 j1 j2
  have every : ∀ k, k < 4 → k ≠ (F a0).1 → k = j1 ∨ k = j2 ∨ k = j3 := by intro k hk hks; omega
  -- some class of `T` has none of its pair symbols on `y'`
  have avoided : ∀ y' ∈ S, sym y' p ∉ T → ∃ b ∈ T, ∀ j, j < 4 → j ≠ (F a0).1 →
      sym y' (ρ j) ≠ (F b).2.2 j := by
    intro y' hy' hyT
    apply Classical.byContradiction; intro hno
    have wit : ∀ b ∈ T, ∃ j, j < 4 ∧ j ≠ (F a0).1 ∧ sym y' (ρ j) = (F b).2.2 j := by
      intro b hb
      apply Classical.byContradiction; intro hw
      exact hno ⟨b, hb, fun j hj hjs e' => hw ⟨j, hj, hjs, e'⟩⟩
    have dist2 : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ∀ j, j < 4 → j ≠ (F a0).1 →
        sym y' (ρ j) = (F a).2.2 j → sym y' (ρ j) = (F b).2.2 j → False := by
      intro a ha b hb hab j hj hjs e1 e2
      obtain ⟨han, fan, san⟩ := memT a ha
      obtain ⟨hbn, fbn, sbn⟩ := memT b hb
      exact hpairs a b han fan hbn fbn hab j hj (san ▸ hjs) (sbn ▸ hjs) (e1 ▸ e2)
    rw [hTeq] at wit dist2 ndT
    match Trest, hTeq, hT4, ndT, wit, dist2 with
    | t1 :: t2 :: t3 :: _, _, _, ndT, wit, dist2 =>
      simp only [List.nodup_cons, List.mem_cons, not_or] at ndT
      obtain ⟨⟨a01, a02, a03, -⟩, ⟨a12, a13, -⟩, ⟨a23, -⟩, -⟩ := ndT
      obtain ⟨i0, i0l, i0s, i0e⟩ := wit astar (by simp)
      obtain ⟨i1, i1l, i1s, i1e⟩ := wit t1 (by simp)
      obtain ⟨i2, i2l, i2s, i2e⟩ := wit t2 (by simp)
      obtain ⟨i3, i3l, i3s, i3e⟩ := wit t3 (by simp)
      have n01 : i0 ≠ i1 := fun e' => dist2 astar (by simp) t1 (by simp) a01 i0 i0l i0s i0e (e' ▸ i1e)
      have n02 : i0 ≠ i2 := fun e' => dist2 astar (by simp) t2 (by simp) a02 i0 i0l i0s i0e (e' ▸ i2e)
      have n03 : i0 ≠ i3 := fun e' => dist2 astar (by simp) t3 (by simp) a03 i0 i0l i0s i0e (e' ▸ i3e)
      have n12 : i1 ≠ i2 := fun e' => dist2 t1 (by simp) t2 (by simp) a12 i1 i1l i1s i1e (e' ▸ i2e)
      have n13 : i1 ≠ i3 := fun e' => dist2 t1 (by simp) t3 (by simp) a13 i1 i1l i1s i1e (e' ▸ i3e)
      have n23 : i2 ≠ i3 := fun e' => dist2 t2 (by simp) t3 (by simp) a23 i2 i2l i2s i2e (e' ▸ i3e)
      omega
  refine ⟨q1, ρ, (F a0).1, T, fun k => sym ((F astar).2.1 k) q1, o, fun a => (F a).2.2,
    ⟨R, hs, ndT, hT4, fun a ha => ⟨(memT a ha).1, (memT a ha).2.1⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro k k' hk hk' hks hk's eq
    exact dS.2.2.2.2 k k' hk hk' (ssn ▸ hks) (ssn ▸ hk's) eq
  · intro a ha k hk hks
    obtain ⟨han, fan, san⟩ := memT a ha
    have dA := hF a ⟨han, fan⟩
    obtain ⟨hx, hxp, hx1, hx2, hx3, -⟩ := dA.2.1 k hk (san ▸ hks)
    refine ⟨_, hx, hxp, claimE a ha k hk hks, hx1, san ▸ hx2, fun k' hk' hk's hk'k => ?_⟩
    exact hx3 k' hk' (san ▸ hk's) hk'k
  · intro a ha k hk hks
    obtain ⟨han, fan, san⟩ := memT a ha
    exact ((hF a ⟨han, fan⟩).2.2.1 k hk (san ▸ hks)).1
  · intro a ha b hb hab k hk hks
    obtain ⟨han, fan, san⟩ := memT a ha
    obtain ⟨hbn, fbn, sbn⟩ := memT b hb
    exact hpairs a b han fan hbn fbn hab k hk (san ▸ hks) (sbn ▸ hks)
  · intro y' hy' hyT k hk hks
    obtain ⟨b, hb, hN⟩ := avoided y' hy' hyT
    have := agrO y' hy' hyT b hb k hk hks
    rw [sumTo_zero _ 4 fun j hj => by
      by_cases e1 : j = (F a0).1 ∨ j = k
      · simp [e1]
      · simp only [e1, ite_false]
        have : ¬ j = (F a0).1 := fun e' => e1 (Or.inl e')
        simp [hN j hj this]] at this
    omega
  · intro y' hy' hyT a ha
    obtain ⟨b, hb, hN⟩ := avoided y' hy' hyT
    have zero : ∀ k, k < 4 → k ≠ (F a0).1 →
        sumTo (fun j => if j = (F a0).1 ∨ j = k then 0 else
          if sym y' (ρ j) = (F b).2.2 j then 1 else 0) 4 = 0 := by
      intro k _ _
      exact sumTo_zero _ 4 fun j hj => by
        by_cases e1 : j = (F a0).1 ∨ j = k
        · simp [e1]
        · simp only [e1, ite_false]
          have : ¬ j = (F a0).1 := fun e' => e1 (Or.inl e')
          simp [hN j hj this]
    have ev : ∀ k, k < 4 → k ≠ (F a0).1 →
        (sumTo (fun j => if j = (F a0).1 ∨ j = k then 0 else
          if sym y' (ρ j) = (F a).2.2 j then 1 else 0) 4) % 2 = 0 := by
      intro k hk hks
      have e1 := agrO y' hy' hyT a ha k hk hks
      have e2 := agrO y' hy' hyT b hb k hk hks
      rw [zero k hk hks] at e2
      omega
    have s1 := ev j1 hj1 j1s
    have s2 := ev j2 hj2 j2s
    have s3 := ev j3 hj3 j3s
    rw [twoSum y' hy' hyT a ha j1 hj1 j1s j2 j3 hj2 hj3 j2s j21 j3s j31 (Ne.symm j32)] at s1
    rw [twoSum y' hy' hyT a ha j2 hj2 j2s j1 j3 hj1 hj3 j1s (Ne.symm j21) j3s j32 (Ne.symm j31)] at s2
    rw [twoSum y' hy' hyT a ha j3 hj3 j3s j1 j2 hj1 hj2 j1s (Ne.symm j31) j2s (Ne.symm j32) (Ne.symm j21)] at s3
    have i1 := ind_le_one (sym y' (ρ j1) = (F a).2.2 j1)
    have i2 := ind_le_one (sym y' (ρ j2) = (F a).2.2 j2)
    have i3 := ind_le_one (sym y' (ρ j3) = (F a).2.2 j3)
    by_cases g1 : sym y' (ρ j1) = (F a).2.2 j1
    · right
      have g2 : sym y' (ρ j2) = (F a).2.2 j2 := by
        apply Classical.byContradiction; intro g2; simp [g1, g2] at s3
      have g3 : sym y' (ρ j3) = (F a).2.2 j3 := by
        apply Classical.byContradiction; intro g3; simp [g1, g3] at s2
      intro k hk hks
      rcases every k hk hks with rfl | rfl | rfl <;> assumption
    · left
      have g2 : ¬ sym y' (ρ j2) = (F a).2.2 j2 := by intro g2; simp [g1, g2] at s3
      have g3 : ¬ sym y' (ρ j3) = (F a).2.2 j3 := by intro g3; simp [g1, g3] at s2
      intro k hk hks
      rcases every k hk hks with rfl | rfl | rfl <;> assumption

end XorPower
