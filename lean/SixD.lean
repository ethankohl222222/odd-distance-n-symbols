/-
  Length 6: the end of the proof of Theorem 6 (Section 11.6, Steps 1 to 3).
-/
import SixC

set_option linter.unusedSimpArgs false

namespace XorPower

/-! ## Facts about the roles of the places and about `Shape` -/

theorem Roles.cover {p q1 : Nat} {ρ : Nat → Nat} (R : Roles p q1 ρ) {j : Nat} (hj : j < 6) :
    j = p ∨ j = q1 ∨ ∃ k, k < 4 ∧ j = ρ k := by
  -- the sum of the indicator of `j` over the six places is `1`
  have := R.sum (fun i => if i = j then 1 else 0)
  rw [sumTo_single _ 6 j hj fun i _ hij => by simp [hij]] at this
  simp only [ite_true, sumTo] at this
  by_cases e1 : p = j
  · exact Or.inl e1.symm
  by_cases e2 : q1 = j
  · exact Or.inr (Or.inl e2.symm)
  by_cases e3 : ρ 0 = j
  · exact Or.inr (Or.inr ⟨0, by omega, e3.symm⟩)
  by_cases e4 : ρ 1 = j
  · exact Or.inr (Or.inr ⟨1, by omega, e4.symm⟩)
  by_cases e5 : ρ 2 = j
  · exact Or.inr (Or.inr ⟨2, by omega, e5.symm⟩)
  by_cases e6 : ρ 3 = j
  · exact Or.inr (Or.inr ⟨3, by omega, e6.symm⟩)
  simp [e1, e2, e3, e4, e5, e6] at this

theorem eq_set_of_agree {x y : Str} (hx : x.length = 6) (hy : y.length = 6) {p : Nat}
    (h : ∀ j, j < 6 → j ≠ p → sym x j = sym y j) : y = x.set p (sym y p) := by
  apply List.ext_getElem (by simp [hx, hy])
  intro j h1 h2
  rw [List.getElem_set]
  split
  · rename_i e; subst e
    simp [sym, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]
  · rename_i e
    have := h j (by omega) (Ne.symm e)
    simp only [sym, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
      List.getElem?_eq_getElem (show j < x.length by omega), Option.getD_some] at this
    exact this.symm

theorem countP_ge_of_sub {L S : List Str} (hL : L.Nodup) (hsub : ∀ x ∈ L, x ∈ S)
    {P : Str → Bool} (hP : ∀ x ∈ L, P x = true) : L.length ≤ S.countP P := by
  obtain ⟨r, hr⟩ := perm_of_subset L S hL hsub
  rw [hr.countP_eq, List.countP_append, List.countP_eq_length.2 hP]
  omega

theorem three_others (s : Nat) : ∃ j1 j2 j3, j1 < 4 ∧ j2 < 4 ∧ j3 < 4 ∧ j1 ≠ s ∧ j2 ≠ s ∧
    j3 ≠ s ∧ j1 ≠ j2 ∧ j1 ≠ j3 ∧ j2 ≠ j3 := by
  obtain ⟨j1, hj1, j1s, -⟩ := lt_three_other' s s
  obtain ⟨j2, hj2, j2s, j21⟩ := lt_three_other' s j1
  obtain ⟨j3, hj3, j3s, j31, j32⟩ := avoid3 s j1 j2
  exact ⟨j1, j2, j3, hj1, hj2, hj3, j1s, j2s, j3s, Ne.symm j21, Ne.symm j31, Ne.symm j32⟩

section shape
variable {n : Nat} {S : List Str} (h : OddSet n 6 S) {p q1 : Nat} {ρ : Nat → Nat} {s : Nat}
  {T : List Nat} {E o : Nat → Nat} {ps : Nat → Nat → Nat} (Sh : Shape n S p q1 ρ s T E o ps)

include Sh in
theorem Shape.four : ∃ t0 t1 t2 t3, t0 ∈ T ∧ t1 ∈ T ∧ t2 ∈ T ∧ t3 ∈ T ∧ t0 ≠ t1 ∧ t0 ≠ t2 ∧
    t0 ≠ t3 ∧ t1 ≠ t2 ∧ t1 ≠ t3 ∧ t2 ≠ t3 := by
  have hT := Sh.hT
  have hT4 := Sh.hT4
  match T, hT, hT4 with
  | t0 :: t1 :: t2 :: t3 :: _, hT, _ =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hT
    obtain ⟨⟨a01, a02, a03, -⟩, ⟨a12, a13, -⟩, ⟨a23, -⟩, -⟩ := hT
    exact ⟨t0, t1, t2, t3, by simp, by simp, by simp, by simp, a01, a02, a03, a12, a13, a23⟩

include Sh in
/-- A symbol that every class of `T` shows at some place occurs at least four times there. -/
theorem Shape.freq_ge {q c : Nat}
    (hq : ∀ a ∈ T, ∃ x ∈ S, sym x p = a ∧ sym x q = c) : 4 ≤ freq S q c := by
  obtain ⟨t0, t1, t2, t3, m0, m1, m2, m3, a01, a02, a03, a12, a13, a23⟩ := Sh.four
  obtain ⟨x0, h0, p0, c0⟩ := hq t0 m0
  obtain ⟨x1, h1, p1, c1⟩ := hq t1 m1
  obtain ⟨x2, h2, p2, c2⟩ := hq t2 m2
  obtain ⟨x3, h3, p3, c3⟩ := hq t3 m3
  have hL : [x0, x1, x2, x3].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩ <;> intro e <;> subst e <;> simp_all
  have := countP_ge_of_sub (P := fun x => decide (sym x q = c)) hL
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption)
    (by intro x hx; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> simp [*])
  rw [freq_eq]; simpa using this

include Sh in
theorem Shape.freqE {k : Nat} (hk : k < 4) (hks : k ≠ s) : 4 ≤ freq S q1 (E k) :=
  Sh.freq_ge fun a ha => by
    obtain ⟨x, hx, hp, he, -⟩ := Sh.cls a ha k hk hks; exact ⟨x, hx, hp, he⟩

include Sh in
theorem Shape.freqO : 4 ≤ freq S (ρ s) (o s) :=
  Sh.freq_ge fun a ha => by
    obtain ⟨k, hk, hks, -⟩ := lt_three_other' s s
    obtain ⟨x, hx, hp, -, -, ho, -⟩ := Sh.cls a ha k hk hks; exact ⟨x, hx, hp, ho⟩

include Sh in
/-- Every string of a class of `T` is one of its three strings. -/
theorem Shape.class_mem {x : Str} (hx : x ∈ S) (hxT : sym x p ∈ T) :
    ∃ k, k < 4 ∧ k ≠ s ∧ sym x q1 = E k ∧ sym x (ρ k) = o k ∧ sym x (ρ s) = o s ∧
      ∀ k', k' < 4 → k' ≠ s → k' ≠ k → sym x (ρ k') = ps (sym x p) k' := by
  obtain ⟨-, fa⟩ := Sh.hTf _ hxT
  obtain ⟨j1, j2, j3, hj1, hj2, hj3, j1s, j2s, j3s, j12, j13, j23⟩ := three_others s
  obtain ⟨x1, h1, p1, e1, o1, s1, r1⟩ := Sh.cls _ hxT j1 hj1 j1s
  obtain ⟨x2, h2, p2, e2, o2, s2, r2⟩ := Sh.cls _ hxT j2 hj2 j2s
  obtain ⟨x3, h3, p3, e3, o3, s3, r3⟩ := Sh.cls _ hxT j3 hj3 j3s
  have ps1 := Sh.hps _ hxT j1 hj1 j1s
  have ps2 := Sh.hps _ hxT j2 hj2 j2s
  have ps3 := Sh.hps _ hxT j3 hj3 j3s
  have n12 : x1 ≠ x2 := fun e => by subst e; rw [r1 j2 hj2 j2s (Ne.symm j12)] at o2; exact ps2 o2
  have n13 : x1 ≠ x3 := fun e => by subst e; rw [r1 j3 hj3 j3s (Ne.symm j13)] at o3; exact ps3 o3
  have n23 : x2 ≠ x3 := fun e => by subst e; rw [r2 j3 hj3 j3s (Ne.symm j23)] at o3; exact ps3 o3
  by_cases e1' : x = x1
  · subst e1'; exact ⟨j1, hj1, j1s, e1, o1, s1, r1⟩
  by_cases e2' : x = x2
  · subst e2'; exact ⟨j2, hj2, j2s, e2, o2, s2, r2⟩
  by_cases e3' : x = x3
  · subst e3'; exact ⟨j3, hj3, j3s, e3, o3, s3, r3⟩
  exfalso
  have hL' : [x, x1, x2, x3].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true]
    exact ⟨⟨e1', e2', e3'⟩, ⟨n12, n13⟩, n23⟩
  have c4 := countP_ge_of_sub (P := fun y => decide (sym y p = sym x p)) hL'
    (by intro y hy; simp at hy; rcases hy with rfl | rfl | rfl | rfl <;> assumption)
    (by intro y hy; simp at hy; rcases hy with rfl | rfl | rfl | rfl <;> simp [*])
  rw [← freq_eq, fa] at c4
  simp at c4

include Sh in
/-- The strings of a class of `T` all show `o s` at `ρ s`. -/
theorem Shape.class_o {x : Str} (hx : x ∈ S) (hxT : sym x p ∈ T) : sym x (ρ s) = o s := by
  obtain ⟨_, _, _, _, _, h5, _⟩ := Sh.class_mem hx hxT; exact h5

include Sh in
theorem Shape.class_E {x : Str} (hx : x ∈ S) (hxT : sym x p ∈ T) :
    ∃ k, k < 4 ∧ k ≠ s ∧ sym x q1 = E k := by
  obtain ⟨k, hk, hks, he, _⟩ := Sh.class_mem hx hxT; exact ⟨k, hk, hks, he⟩

include Sh in
/-- (∗) and the forms (C), (D): a string that does not show `o s` at `ρ s` shows `o` at all
places `ρ k` but at most one, and where it does not, it shows `E k` at `q1`. -/
theorem Shape.formD {y : Str} (hy : y ∈ S) (hy5 : sym y (ρ s) ≠ o s) {k : Nat} (hk : k < 4)
    (hks : k ≠ s) (hyk : sym y (ρ k) ≠ o k) :
    sym y q1 = E k ∧ ∀ k', k' < 4 → k' ≠ s → k' ≠ k → sym y (ρ k') = o k' := by
  have hyT : sym y p ∉ T := fun hT => hy5 (Sh.class_o hy hT)
  have e1 := Sh.par y hy hyT k hk hks
  simp only [hyk, hy5, ite_false, Nat.add_zero] at e1
  have hE : sym y q1 = E k := by
    apply Classical.byContradiction; intro hne; simp [hne] at e1
  refine ⟨hE, fun k' hk' hk's hk'k => ?_⟩
  have e2 := Sh.par y hy hyT k' hk' hk's
  have : ¬ (sym y q1 = E k') := fun e => hk'k (Sh.hE k' k hk' hk hk's hks (e ▸ hE))
  simp only [this, hy5, ite_false, Nat.zero_add, Nat.add_zero] at e2
  apply Classical.byContradiction; intro hne; simp [hne] at e2

include Sh in
/-- The forms (A) and (B): a string outside the classes of `T` that does not show any `E k` at
`q1` shows `o s` at `ρ s` and no `o` at the other `ρ k`, or the other way round. -/
theorem Shape.formAB {y : Str} (hy : y ∈ S) (hyT : sym y p ∉ T)
    (hyE : ∀ k, k < 4 → k ≠ s → sym y q1 ≠ E k) :
    (sym y (ρ s) = o s ∧ ∀ k, k < 4 → k ≠ s → sym y (ρ k) ≠ o k) ∨
      (sym y (ρ s) ≠ o s ∧ ∀ k, k < 4 → k ≠ s → sym y (ρ k) = o k) := by
  by_cases h5 : sym y (ρ s) = o s
  · left; refine ⟨h5, fun k hk hks e => ?_⟩
    have := Sh.par y hy hyT k hk hks
    simp [hyE k hk hks, e, h5] at this
  · right; refine ⟨h5, fun k hk hks => ?_⟩
    have := Sh.par y hy hyT k hk hks
    apply Classical.byContradiction; intro e
    simp [hyE k hk hks, e, h5] at this

end shape

theorem set_sym_self {x : Str} {p : Nat} (hp : p < x.length) : x.set p (sym x p) = x := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  rw [List.getElem_set]
  split
  · rename_i e; subst e; simp [sym, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
  · rfl

/-! ## Lemma 10 at every place, and the shape at a place without private symbols -/

/-- The three facts of Lemma 10, at every place. -/
def L10 (n : Nat) (S : List Str) : Prop :=
  ∀ p, p < 6 → numF S p n 5 ≤ 3 ∧ (3 ≤ numF S p n 3 → ∀ c, c < n → freq S p c ≠ 7) ∧ L10c n S p

theorem shape_of_nopriv {n : Nat} {S : List Str} (h : OddSet n 6 S) (hn : n % 4 = 2)
    (hn10 : 10 ≤ n) (hS : S.length = 6 * (n - 2)) (H : L10 n S) {p : Nat} (hp : p < 6)
    (hnp : ∀ c, c < n → freq S p c ≠ 1) : ∃ q1 ρ s T E o ps, Shape n S p q1 ρ s T E o ps := by
  obtain ⟨ha, hb, hc⟩ := H p hp
  exact lemma12 h hn hn10 hS (lemma11 h hn hn10 hS hp hnp ha hb) hc

/-! ## Step 2: place 5 has a private symbol -/

theorem step2 {n : Nat} {S : List Str} (h : OddSet n 6 S) (hn : n % 4 = 2) (hn10 : 10 ≤ n)
    (hS : S.length = 6 * (n - 2)) (H : L10 n S) {p q1 : Nat} {ρ : Nat → Nat} {s : Nat}
    {T : List Nat} {E o : Nat → Nat} {ps : Nat → Nat → Nat} (Sh : Shape n S p q1 ρ s T E o ps)
    (hnp : ∀ c, c < n → freq S p c ≠ 1) : ∃ c, c < n ∧ freq S (ρ s) c = 1 := by
  have R := Sh.roles
  have hs := Sh.hs
  have h5 := (R.hρ s hs)
  apply Classical.byContradiction; intro hno
  have hnp5 : ∀ c, c < n → freq S (ρ s) c ≠ 1 := fun c hc e => hno ⟨c, hc, e⟩
  obtain ⟨q1', ρ', s', T', E', o', ps', Sh'⟩ := shape_of_nopriv h hn hn10 hS H h5.1 hnp5
  have R' := Sh'.roles
  have hs' := Sh'.hs
  -- `o s` occurs at least four times at `ρ s`, so it is not in `T'`
  have oT : o s ∉ T' := fun m => by have := (Sh'.hTf _ m).2; have := Sh.freqO; omega
  -- one of the places `ρ' k'` is one of the places `ρ k`
  obtain ⟨i1, i2, i3, hi1, hi2, hi3, i1s, i2s, i3s, i12, i13, i23⟩ := three_others s'
  have where_ : ∀ j, j < 4 → j ≠ s' → ρ' j = p ∨ ρ' j = q1 ∨ ∃ k, k < 4 ∧ k ≠ s ∧ ρ' j = ρ k := by
    intro j hj _
    rcases R.cover (R'.hρ j hj).1 with e | e | ⟨k, hk, e⟩
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
    · refine Or.inr (Or.inr ⟨k, hk, fun eks => ?_, e⟩)
      subst eks; exact (R'.hρ j hj).2.1 e
  have common : ∃ k', k' < 4 ∧ k' ≠ s' ∧ ∃ k, k < 4 ∧ k ≠ s ∧ ρ' k' = ρ k := by
    apply Classical.byContradiction; intro hno'
    have pq : ∀ j, j < 4 → j ≠ s' → ρ' j = p ∨ ρ' j = q1 := by
      intro j hj hjs
      rcases where_ j hj hjs with e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact absurd ⟨j, hj, hjs, e⟩ hno'
    have d12 : ρ' i1 ≠ ρ' i2 := fun e => i12 (R'.hinj _ _ hi1 hi2 e)
    have d13 : ρ' i1 ≠ ρ' i3 := fun e => i13 (R'.hinj _ _ hi1 hi3 e)
    have d23 : ρ' i2 ≠ ρ' i3 := fun e => i23 (R'.hinj _ _ hi2 hi3 e)
    have := pq i1 hi1 i1s; have := pq i2 hi2 i2s; have := pq i3 hi3 i3s
    omega
  obtain ⟨k', hk', hk's, k, hk, hks, ek⟩ := common
  -- a class of `T'` whose pair symbol at `ρ' k'` is not `o k`
  obtain ⟨t0, t1, -, -, m0, m1, -, -, a01, -, -, -, -, -⟩ := Sh'.four
  have : ∃ δ ∈ T', ps' δ k' ≠ o k := by
    by_cases e : ps' t0 k' = o k
    · exact ⟨t1, m1, fun e' => Sh'.hpsd t0 m0 t1 m1 a01 k' hk' hk's (e.trans e'.symm)⟩
    · exact ⟨t0, m0, e⟩
  obtain ⟨δ, mδ, hδ⟩ := this
  -- its two strings with the pair symbol at `ρ' k'`
  obtain ⟨jA, hjA, jAs, jAk⟩ := lt_three_other' s' k'
  obtain ⟨jB, hjB, jBs, jBk, jBA⟩ := avoid3 s' k' jA
  obtain ⟨yA, hyA, pA, -, oA, -, rA⟩ := Sh'.cls δ mδ jA hjA jAs
  obtain ⟨yB, hyB, pB, -, oB, -, rB⟩ := Sh'.cls δ mδ jB hjB jBs
  have psA := Sh'.hps δ mδ jA hjA jAs
  have hne : yA ≠ yB := fun e => by subst e; rw [rB jA hjA jAs (Ne.symm jBA)] at oA; exact psA oA
  -- both show `ps' δ k'` at `ρ k` and `δ ≠ o s` at `ρ s`
  have kA : sym yA (ρ k) = ps' δ k' := by rw [← ek]; exact rA k' hk' hk's (Ne.symm jAk)
  have kB : sym yB (ρ k) = ps' δ k' := by rw [← ek]; exact rB k' hk' hk's (Ne.symm jBk)
  have sA : sym yA (ρ s) ≠ o s := by rw [pA]; exact fun e => oT (e ▸ mδ)
  have sB : sym yB (ρ s) ≠ o s := by rw [pB]; exact fun e => oT (e ▸ mδ)
  have nA : sym yA (ρ k) ≠ o k := by rw [kA]; exact hδ
  have nB : sym yB (ρ k) ≠ o k := by rw [kB]; exact hδ
  obtain ⟨qA, rA'⟩ := Sh.formD hyA sA hk hks nA
  obtain ⟨qB, rB'⟩ := Sh.formD hyB sB hk hks nB
  -- so they differ only at `p`
  have agree : ∀ j, j < 6 → j ≠ p → sym yA j = sym yB j := by
    intro j hj hjp
    rcases R.cover hj with e | e | ⟨i, hi, e⟩
    · exact absurd e hjp
    · rw [e, qA, qB]
    · rw [e]
      by_cases eis : i = s
      · subst eis; rw [pA, pB]
      by_cases eik : i = k
      · subst eik; rw [kA, kB]
      rw [rA' i hi eis eik, rB' i hi eis eik]
  have lA := (h.1 yA hyA).1
  have lB := (h.1 yB hyB).1
  have eqB := eq_set_of_agree lA lB agree
  have hpp : sym yB p ≠ sym yA p := by
    intro e; apply hne; rw [eqB, e, set_sym_self (by rw [lA]; exact R.hp)]
  have := lemmaA_set h hyA (c := sym yB p) R.hp hpp (eqB ▸ hyB)
  exact hnp _ (sym_lt_n h hyA R.hp) this

/-! ## Step 3: place 1 has no private symbol, and place 5 has one: impossible -/

set_option maxHeartbeats 4000000 in
theorem step3 {n : Nat} {S : List Str} (h : OddSet n 6 S) (hn : n % 4 = 2) (hn10 : 10 ≤ n)
    (hS : S.length = 6 * (n - 2)) (H : L10 n S) {p q1 : Nat} {ρ : Nat → Nat} {s : Nat}
    {T : List Nat} {E o : Nat → Nat} {ps : Nat → Nat → Nat} (Sh : Shape n S p q1 ρ s T E o ps)
    (hnp1 : ∀ c, c < n → freq S q1 c ≠ 1) (h5 : ∃ c, c < n ∧ freq S (ρ s) c = 1) : False := by
  have R := Sh.roles
  have hs := Sh.hs
  obtain ⟨P', ρ', s', T', E', o', ps', Sh'⟩ := shape_of_nopriv h hn hn10 hS H R.hq1 hnp1
  have R' := Sh'.roles
  have hs' := Sh'.hs
  obtain ⟨δ, -, -, -, mδ, -⟩ := Sh'.four
  have fδ := (Sh'.hTf δ mδ).2
  have δE : ∀ k, k < 4 → k ≠ s → δ ≠ E k := fun k hk hks e => by
    have := Sh.freqE hk hks; rw [← e] at this; omega
  -- the three strings of the class of `δ` at `q1`
  obtain ⟨i1, i2, i3, hi1, hi2, hi3, i1s, i2s, i3s, i12, i13, i23⟩ := three_others s'
  obtain ⟨z1, hz1, p1, e1, o1, s1, r1⟩ := Sh'.cls δ mδ i1 hi1 i1s
  obtain ⟨z2, hz2, p2, e2, o2, s2, r2⟩ := Sh'.cls δ mδ i2 hi2 i2s
  obtain ⟨z3, hz3, p3, e3, o3, s3, r3⟩ := Sh'.cls δ mδ i3 hi3 i3s
  have ps1 := Sh'.hps δ mδ i1 hi1 i1s
  have ps2 := Sh'.hps δ mδ i2 hi2 i2s
  have ps3 := Sh'.hps δ mδ i3 hi3 i3s
  -- they have the forms (A) or (B) at `p`
  have notT : ∀ z ∈ S, sym z q1 = δ → sym z p ∉ T := fun z hz e hT => by
    obtain ⟨k, hk, hks, he⟩ := Sh.class_E hz hT; exact δE k hk hks (e.symm.trans he)
  have AB : ∀ z ∈ S, sym z q1 = δ →
      (sym z (ρ s) = o s ∧ ∀ k, k < 4 → k ≠ s → sym z (ρ k) ≠ o k) ∨
        (sym z (ρ s) ≠ o s ∧ ∀ k, k < 4 → k ≠ s → sym z (ρ k) = o k) :=
    fun z hz e => Sh.formAB hz (notT z hz e) fun k hk hks e' => δE k hk hks (e ▸ e')
  -- the places where all three agree
  have only : ∀ j, j < 6 → sym z1 j = sym z2 j → sym z1 j = sym z3 j → j = q1 ∨ j = ρ' s' := by
    intro j hj a12 a13
    rcases R'.cover hj with e | e | ⟨i, hi, e⟩
    · exact Or.inl e
    · exfalso; subst e; rw [e1, e2] at a12; exact i12 (Sh'.hE i1 i2 hi1 hi2 i1s i2s a12)
    · by_cases eis : i = s'
      · exact Or.inr (by rw [e, eis])
      exfalso
      rcases (by omega : i = i1 ∨ i = i2 ∨ i = i3) with rfl | rfl | rfl
      · rw [e, o1, r2 i hi eis i12] at a12; exact ps1 a12.symm
      · rw [e, o2, r1 i hi eis (Ne.symm i12)] at a12; exact ps2 a12
      · rw [e, o3, r1 i hi eis (Ne.symm i13)] at a13; exact ps3 a13
  -- a string of form (A) and one of form (B) in the class are impossible
  have mixed : ∀ za zb, za ∈ S → zb ∈ S → za ≠ zb → sym za q1 = δ → sym zb q1 = δ →
      sym za (ρ' s') = o' s' → sym zb (ρ' s') = o' s' →
      sym za (ρ s) = o s → (∀ k, k < 4 → k ≠ s → sym za (ρ k) ≠ o k) →
      sym zb (ρ s) ≠ o s → (∀ k, k < 4 → k ≠ s → sym zb (ρ k) = o k) → False := by
    intro za zb hza hzb hne qa qb sa sb a5 ak b5 bk
    have diff : ∀ k, k < 4 → sym za (ρ k) ≠ sym zb (ρ k) := by
      intro k hk e
      by_cases eks : k = s
      · subst eks; rw [a5] at e; exact b5 e.symm
      · rw [bk k hk eks] at e; exact ak k hk eks e
    -- they agree at `ρ' s'`, which is not `q1`
    have w := R.cover (R'.hρ s' hs').1
    rcases w with e | e | ⟨i, hi, e⟩
    · -- then they agree at `p` and `q1` only
      have ao := agr_odd h hza hzb hne
      rw [agr_roles R] at ao
      have ep : sym za p = sym zb p := by rw [← e, sa, sb]
      simp only [ep, qa, qb, ite_true, diff 0 (by omega), diff 1 (by omega), diff 2 (by omega),
        diff 3 (by omega), ite_false] at ao <;> omega
    · exact (R'.hρ s' hs').2.1 e
    · exact diff i hi (by rw [← e, sa, sb])
  -- all three have form (A)
  have i12' : z1 ≠ z2 := fun e => by subst e; rw [e1] at e2; exact i12 (Sh'.hE _ _ hi1 hi2 i1s i2s e2)
  have i13' : z1 ≠ z3 := fun e => by subst e; rw [e1] at e3; exact i13 (Sh'.hE _ _ hi1 hi3 i1s i3s e3)
  have i23' : z2 ≠ z3 := fun e => by subst e; rw [e2] at e3; exact i23 (Sh'.hE _ _ hi2 hi3 i2s i3s e3)
  have allA : ∀ z, (z = z1 ∨ z = z2 ∨ z = z3) →
      sym z (ρ s) = o s ∧ ∀ k, k < 4 → k ≠ s → sym z (ρ k) ≠ o k := by
    have t1 := AB z1 hz1 p1
    have t2 := AB z2 hz2 p2
    have t3 := AB z3 hz3 p3
    -- no mixing
    have nm : ∀ za zb, za ∈ S → zb ∈ S → za ≠ zb → sym za q1 = δ → sym zb q1 = δ →
        sym za (ρ' s') = o' s' → sym zb (ρ' s') = o' s' →
        ((sym za (ρ s) = o s ∧ ∀ k, k < 4 → k ≠ s → sym za (ρ k) ≠ o k) ↔
          (sym zb (ρ s) = o s ∧ ∀ k, k < 4 → k ≠ s → sym zb (ρ k) ≠ o k)) := by
      intro za zb hza hzb hne qa qb sa sb
      rcases AB za hza qa with ⟨a5, ak⟩ | ⟨a5, ak⟩ <;> rcases AB zb hzb qb with ⟨b5, bk⟩ | ⟨b5, bk⟩
      · exact ⟨fun _ => ⟨b5, bk⟩, fun _ => ⟨a5, ak⟩⟩
      · exact (mixed za zb hza hzb hne qa qb sa sb a5 ak b5 bk).elim
      · exact (mixed zb za hzb hza (Ne.symm hne) qb qa sb sa b5 bk a5 ak).elim
      · exact ⟨fun h' => absurd h'.1 a5, fun h' => absurd h'.1 b5⟩
    have n12 := nm z1 z2 hz1 hz2 i12' p1 p2 s1 s2
    have n13 := nm z1 z3 hz1 hz3 i13' p1 p3 s1 s3
    -- not all three of form (B)
    have notB : sym z1 (ρ s) = o s ∧ ∀ k, k < 4 → k ≠ s → sym z1 (ρ k) ≠ o k := by
      rcases t1 with t1 | ⟨b1, bk1⟩
      · exact t1
      exfalso
      have b2 : ∀ k, k < 4 → k ≠ s → sym z2 (ρ k) = o k := by
        rcases t2 with t2 | t2
        · exact absurd (n12.2 t2).1 b1
        · exact t2.2
      have b3 : ∀ k, k < 4 → k ≠ s → sym z3 (ρ k) = o k := by
        rcases t3 with t3 | t3
        · exact absurd (n13.2 t3).1 b1
        · exact t3.2
      obtain ⟨k1, k2, k3, hk1, hk2, hk3, k1s, k2s, k3s, k12, k13, k23⟩ := three_others s
      have place : ∀ k, k < 4 → k ≠ s → ρ k = ρ' s' := by
        intro k hk hks
        rcases only (ρ k) (R.hρ k hk).1 (by rw [bk1 k hk hks, b2 k hk hks])
          (by rw [bk1 k hk hks, b3 k hk hks]) with e | e
        · exact absurd e (R.hρ k hk).2.2
        · exact e
      exact k12 (R.hinj _ _ hk1 hk2 ((place k1 hk1 k1s).trans (place k2 hk2 k2s).symm))
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact notB
    · exact n12.1 notB
    · exact n13.1 notB
  obtain ⟨a1, ak1⟩ := allA z1 (Or.inl rfl)
  obtain ⟨a2, ak2⟩ := allA z2 (Or.inr (Or.inl rfl))
  obtain ⟨a3, ak3⟩ := allA z3 (Or.inr (Or.inr rfl))
  -- so `ρ' s'` is place 5, with the same symbol `o s`
  have h55 : ρ s = ρ' s' := by
    rcases only (ρ s) (R.hρ s hs).1 (by rw [a1, a2]) (by rw [a1, a3]) with e | e
    · exact absurd e (R.hρ s hs).2.2
    · exact e
  have o55 : o' s' = o s := by rw [← s1, ← h55, a1]
  -- the symbols `o'` at the places `ρ k` are not `o k`, and neither are the `E'` at `P'`
  have F1 : ∀ j, j < 4 → j ≠ s' → ∀ k, k < 4 → k ≠ s → ρ' j = ρ k → o' j ≠ o k := by
    intro j hj hjs k hk hks e
    rcases (by omega : j = i1 ∨ j = i2 ∨ j = i3) with rfl | rfl | rfl
    · rw [← o1, e]; exact ak1 k hk hks
    · rw [← o2, e]; exact ak2 k hk hks
    · rw [← o3, e]; exact ak3 k hk hks
  have F2 : ∀ m, m < 4 → m ≠ s → P' = ρ m → ∀ j, j < 4 → j ≠ s' → E' j ≠ o m := by
    intro m hm hms e j hj hjs
    rcases (by omega : j = i1 ∨ j = i2 ∨ j = i3) with rfl | rfl | rfl
    · rw [← e1, e]; exact ak1 m hm hms
    · rw [← e2, e]; exact ak2 m hm hms
    · rw [← e3, e]; exact ak3 m hm hms
  -- a string with a private symbol at place 5
  obtain ⟨c, hc, fc⟩ := h5
  obtain ⟨y, hy, hyc⟩ := countP_pos_mem (show 0 < S.countP fun x => decide (sym x (ρ s) = c) by
    rw [← freq_eq_countP]; omega)
  simp only [decide_eq_true_eq] at hyc
  have y5 : sym y (ρ s) ≠ o s := by
    rw [hyc]; intro e; have := Sh.freqO; rw [← e] at this; omega
  have y5' : sym y (ρ' s') ≠ o' s' := by rw [← h55, o55]; exact y5
  -- (∗) at `p` and at `q1`
  have starP : ∀ k k', k < 4 → k' < 4 → k ≠ s → k' ≠ s → k ≠ k' →
      sym y (ρ k) ≠ o k → sym y (ρ k') = o k' := fun k k' hk hk' hks hk's hkk' hyk =>
    (Sh.formD hy y5 hk hks hyk).2 k' hk' hk's (Ne.symm hkk')
  have starQ : ∀ j j', j < 4 → j' < 4 → j ≠ s' → j' ≠ s' → j ≠ j' →
      sym y (ρ' j) ≠ o' j → sym y (ρ' j') = o' j' := fun j j' hj hj' hjs hj's hjj' hyj =>
    (Sh'.formD hy y5' hj hjs hyj).2 j' hj' hj's (Ne.symm hjj')
  -- the places `ρ k` with `k ≠ s` are places `ρ' j` with `j ≠ s'` or `P'`
  have toQ : ∀ k, k < 4 → k ≠ s → ρ k ≠ P' → ∃ j, j < 4 ∧ j ≠ s' ∧ ρ k = ρ' j := by
    intro k hk hks hkP
    rcases R'.cover (R.hρ k hk).1 with e | e | ⟨j, hj, e⟩
    · exact absurd e (R.hρ k hk).2.2
    · exact absurd e hkP
    · refine ⟨j, hj, fun ejs => ?_, e⟩
      subst ejs; rw [← h55] at e; exact hks (R.hinj _ _ hk hs e)
  -- where `P'` is
  rcases R.cover R'.hq1 with eP | eP | ⟨m, hm, eP⟩
  · -- `P' = p`: then `y` shows `o` and `o'` at a common place
    obtain ⟨k1, k2, k3, hk1, hk2, hk3, k1s, k2s, k3s, k12, k13, k23⟩ := three_others s
    have nP : ∀ k, k < 4 → ρ k ≠ P' := fun k hk e => (R.hρ k hk).2.1 (e.trans eP)
    obtain ⟨j1, hj1, j1s, ej1⟩ := toQ k1 hk1 k1s (nP k1 hk1)
    obtain ⟨j2, hj2, j2s, ej2⟩ := toQ k2 hk2 k2s (nP k2 hk2)
    obtain ⟨j3, hj3, j3s, ej3⟩ := toQ k3 hk3 k3s (nP k3 hk3)
    have j12 : j1 ≠ j2 := fun e => k12 (R.hinj _ _ hk1 hk2 (by rw [ej1, ej2, e]))
    have j13 : j1 ≠ j3 := fun e => k13 (R.hinj _ _ hk1 hk3 (by rw [ej1, ej3, e]))
    have j23 : j2 ≠ j3 := fun e => k23 (R.hinj _ _ hk2 hk3 (by rw [ej2, ej3, e]))
    -- at each of the three places, `y` misses `o` or `o'`
    have miss : ∀ k j, k < 4 → k ≠ s → j < 4 → j ≠ s' → ρ k = ρ' j →
        sym y (ρ k) ≠ o k ∨ sym y (ρ' j) ≠ o' j := by
      intro k j hk hks hj hjs e
      by_cases a : sym y (ρ k) = o k
      · right; rw [← e, a]; exact (F1 j hj hjs k hk hks e.symm).symm
      · exact Or.inl a
    rcases miss k1 j1 hk1 k1s hj1 j1s ej1 with m1 | m1 <;>
    rcases miss k2 j2 hk2 k2s hj2 j2s ej2 with m2 | m2 <;>
    rcases miss k3 j3 hk3 k3s hj3 j3s ej3 with m3 | m3
    · exact m2 (starP k1 k2 hk1 hk2 k1s k2s k12 m1)
    · exact m2 (starP k1 k2 hk1 hk2 k1s k2s k12 m1)
    · exact m3 (starP k1 k3 hk1 hk3 k1s k3s k13 m1)
    · exact m3 (starQ j2 j3 hj2 hj3 j2s j3s j23 m2)
    · exact m3 (starP k2 k3 hk2 hk3 k2s k3s k23 m2)
    · exact m3 (starQ j1 j3 hj1 hj3 j1s j3s j13 m1)
    · exact m2 (starQ j1 j2 hj1 hj2 j1s j2s j12 m1)
    · exact m2 (starQ j1 j2 hj1 hj2 j1s j2s j12 m1)
  · exact R'.hpq eP
  · -- `P' = ρ m`
    have hms : m ≠ s := fun e => by
      subst e; exact (R'.hρ s' hs').2.2 (by rw [← h55, ← eP])
    obtain ⟨ka, hka, kas, kam⟩ := lt_three_other' s m
    obtain ⟨kb, hkb, kbs, kbm, kba⟩ := avoid3 s m ka
    have nPa : ρ ka ≠ P' := fun e => kam (R.hinj _ _ hka hm (e.trans eP))
    have nPb : ρ kb ≠ P' := fun e => kbm (R.hinj _ _ hkb hm (e.trans eP))
    obtain ⟨ja, hja, jas, eja⟩ := toQ ka hka kas nPa
    obtain ⟨jb, hjb, jbs, ejb⟩ := toQ kb hkb kbs nPb
    have jab : ja ≠ jb := fun e => kba (R.hinj _ _ hkb hka (by rw [eja, ejb, e]))
    by_cases ya : sym y (ρ' ja) = o' ja
    · by_cases yb : sym y (ρ' jb) = o' jb
      · -- `y` misses `o` at both `ρ ka` and `ρ kb`
        have na : sym y (ρ ka) ≠ o ka := by rw [eja, ya]; exact F1 ja hja jas ka hka kas eja.symm
        have nb : sym y (ρ kb) ≠ o kb := by rw [ejb, yb]; exact F1 jb hjb jbs kb hkb kbs ejb.symm
        exact nb (starP ka kb hka hkb kas kbs (Ne.symm kba) na)
      · -- (D) at `q1`, with `jb`
        obtain ⟨yP, -⟩ := Sh'.formD hy y5' hjb jbs yb
        have na : sym y (ρ ka) ≠ o ka := by rw [eja, ya]; exact F1 ja hja jas ka hka kas eja.symm
        have nm : sym y (ρ m) ≠ o m := by rw [← eP, yP]; exact F2 m hm hms eP jb hjb jbs
        exact nm (starP ka m hka hm kas hms kam na)
    · -- (D) at `q1`, with `ja`
      obtain ⟨yP, yo⟩ := Sh'.formD hy y5' hja jas ya
      have nb : sym y (ρ kb) ≠ o kb := by
        rw [ejb, yo jb hjb jbs (Ne.symm jab)]; exact F1 jb hjb jbs kb hkb kbs ejb.symm
      have nm : sym y (ρ m) ≠ o m := by rw [← eP, yP]; exact F2 m hm hms eP ja hja jas
      exact nm (starP kb m hkb hm kbs hms kbm nb)

end XorPower
