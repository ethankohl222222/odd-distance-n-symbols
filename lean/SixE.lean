/-
  Length 6: Step 1 of Section 11.6 (place 1 or place 5 has no private symbol), and Theorem 6.
-/
import SixD

set_option linter.unusedSimpArgs false

namespace XorPower

theorem eq_of_agree6 {x y : Str} (hx : x.length = 6) (hy : y.length = 6)
    (h : ∀ j, j < 6 → sym x j = sym y j) : x = y := by
  have e := eq_set_of_agree hx hy (p := 0) fun j hj _ => h j hj
  rw [← h 0 (by omega), set_sym_self (by omega)] at e
  exact e.symm

section step1
variable {n : Nat} {S : List Str} (h : OddSet n 6 S) {p q1 : Nat} {ρ : Nat → Nat} {s : Nat}
  {T : List Nat} {E o : Nat → Nat} {ps : Nat → Nat → Nat} (Sh : Shape n S p q1 ρ s T E o ps)

/-- `y` is in `L_a`: outside the classes of `T`, with all the pair symbols of `a`. -/
def inL (p : Nat) (ρ : Nat → Nat) (s : Nat) (T : List Nat) (ps : Nat → Nat → Nat) (a : Nat)
    (y : Str) : Bool :=
  decide (sym y p ∉ T) && (List.range 4).all fun k => k == s || sym y (ρ k) == ps a k

theorem inL_iff {p : Nat} {ρ : Nat → Nat} {s : Nat} {T : List Nat} {ps : Nat → Nat → Nat} {a : Nat}
    {y : Str} : inL p ρ s T ps a y = true ↔
      sym y p ∉ T ∧ ∀ k, k < 4 → k ≠ s → sym y (ρ k) = ps a k := by
  simp only [inL, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun k hk hks => (h2 k hk).resolve_left hks⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun k hk => ?_⟩
    by_cases e : k = s
    · exact Or.inl e
    · exact Or.inr (h2 k hk e)

include Sh in
/-- The strings of `L_a` have form (A). -/
theorem Shape.inL_form {a : Nat} (ha : a ∈ T) {y : Str} (hy : y ∈ S)
    (hL : inL p ρ s T ps a y = true) :
    sym y (ρ s) = o s ∧ ∀ k, k < 4 → k ≠ s → sym y q1 ≠ E k := by
  rw [inL_iff] at hL
  obtain ⟨j1, j2, j3, hj1, hj2, hj3, j1s, j2s, j3s, j12, j13, j23⟩ := three_others s
  have nz : ∀ k, k < 4 → k ≠ s → sym y (ρ k) ≠ o k := fun k hk hks => by
    rw [hL.2 k hk hks]; exact Sh.hps a ha k hk hks
  have h5 : sym y (ρ s) = o s := by
    apply Classical.byContradiction; intro h5
    have e1 := (Sh.formD hy h5 hj1 j1s (nz j1 hj1 j1s)).1
    have e2 := (Sh.formD hy h5 hj2 j2s (nz j2 hj2 j2s)).1
    exact j12 (Sh.hE _ _ hj1 hj2 j1s j2s (e1.symm.trans e2))
  refine ⟨h5, fun k hk hks e => ?_⟩
  have := Sh.par y hy hL.1 k hk hks
  simp [e, nz k hk hks, h5] at this

include h Sh in
/-- Two strings of `L_a` have private symbols at `q1`. -/
theorem Shape.inL_two (hnp : ∀ c, c < n → freq S p c ≠ 1) {a : Nat} (ha : a ∈ T) {y y' : Str} (hy : y ∈ S)
    (hy' : y' ∈ S) (hne : y ≠ y') (hL : inL p ρ s T ps a y = true)
    (hL' : inL p ρ s T ps a y' = true) : freq S q1 (sym y q1) = 1 := by
  have R := Sh.roles
  have f := Sh.inL_form ha hy hL
  have f' := Sh.inL_form ha hy' hL'
  rw [inL_iff] at hL hL'
  have agreeR : ∀ k, k < 4 → sym y (ρ k) = sym y' (ρ k) := by
    intro k hk
    by_cases eks : k = s
    · subst eks; rw [f.1, f'.1]
    · rw [hL.2 k hk eks, hL'.2 k hk eks]
  have ao := agr_odd h hy hy' hne
  rw [agr_roles R] at ao
  simp only [agreeR 0 (by omega), agreeR 1 (by omega), agreeR 2 (by omega), agreeR 3 (by omega),
    ite_true] at ao
  have ly := (h.1 y hy).1
  have ly' := (h.1 y' hy').1
  by_cases eq1 : sym y q1 = sym y' q1
  · -- then they differ only at `p`, and `p` would have a private symbol
    exfalso
    have hp : ¬ (sym y p = sym y' p) := by intro e; simp [e, eq1] at ao
    have ag : ∀ j, j < 6 → j ≠ p → sym y j = sym y' j := by
      intro j hj hjp
      rcases R.cover hj with e | e | ⟨k, hk, e⟩
      · exact absurd e hjp
      · rw [e, eq1]
      · rw [e, agreeR k hk]
    have e2 := eq_set_of_agree ly ly' ag
    exact hnp _ (sym_lt_n h hy R.hp) (lemmaA_set h hy R.hp (Ne.symm hp) (e2 ▸ hy'))
  · -- they differ only at `q1`
    have hp : sym y p = sym y' p := by
      apply Classical.byContradiction; intro e; simp [e, eq1] at ao
    have ag : ∀ j, j < 6 → j ≠ q1 → sym y j = sym y' j := by
      intro j hj hjq
      rcases R.cover hj with e | e | ⟨k, hk, e⟩
      · rw [e, hp]
      · exact absurd e hjq
      · rw [e, agreeR k hk]
    have e2 := eq_set_of_agree ly ly' ag
    exact lemmaA_set h hy R.hq1 (Ne.symm eq1) (e2 ▸ hy')

include h Sh in
/-- Strings of `L_a` and `L_b` for different `a, b` cannot both have private symbols at `q1`. -/
theorem Shape.inL_pair (hn : n % 4 = 2) (hn6 : 6 ≤ n) (hS : S.length = 6 * (n - 2)) {a b : Nat}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) {y w : Str} (hy : y ∈ S) (hw : w ∈ S)
    (hL : inL p ρ s T ps a y = true) (hL' : inL p ρ s T ps b w = true)
    (py : freq S q1 (sym y q1) = 1) (pw : freq S q1 (sym w q1) = 1) : False := by
  have R := Sh.roles
  obtain ⟨k, hk, hks, -⟩ := lt_three_other' s s
  rw [inL_iff] at hL hL'
  have hne : y ≠ w := fun e => by
    subst e; exact Sh.hpsd a ha b hb hab k hk hks ((hL.2 k hk hks).symm.trans (hL'.2 k hk hks))
  have := private_pair h hn hn6 hS hy hw hne R.hq1 py pw (R.hρ k hk).1 (R.hρ k hk).2.2
  rw [hL.2 k hk hks, hL'.2 k hk hks] at this
  exact Sh.hpsd a ha b hb hab k hk hks this

include h Sh in
/-- Two strings of a class of `T` with `o k` at `ρ k` are equal. -/
theorem Shape.class_unique {x x' : Str} (hx : x ∈ S) (hx' : x' ∈ S) (hT : sym x p ∈ T)
    (hpp : sym x' p = sym x p) {k : Nat} (hk : k < 4) (hks : k ≠ s) (ho : sym x (ρ k) = o k)
    (ho' : sym x' (ρ k) = o k) : x = x' := by
  have R := Sh.roles
  have hT' : sym x' p ∈ T := hpp ▸ hT
  obtain ⟨kx, hkx, kxs, qx, ox, sx, rx⟩ := Sh.class_mem hx hT
  obtain ⟨ky, hky, kys, qy, oy, sy, ry⟩ := Sh.class_mem hx' hT'
  have ekx : kx = k := by
    apply Classical.byContradiction; intro e
    rw [rx k hk hks (Ne.symm e)] at ho; exact Sh.hps _ hT k hk hks ho
  have eky : ky = k := by
    apply Classical.byContradiction; intro e
    rw [ry k hk hks (Ne.symm e)] at ho'; exact Sh.hps _ hT' k hk hks ho'
  apply eq_of_agree6 (h.1 x hx).1 (h.1 x' hx').1
  intro j hj
  rcases R.cover hj with e | e | ⟨i, hi, e⟩
  · rw [e, hpp]
  · rw [e, qx, qy, ekx, eky]
  · rw [e]
    by_cases eis : i = s
    · rw [eis, sx, sy]
    by_cases eik : i = k
    · rw [eik, ho, ho']
    rw [rx i hi eis (ekx ▸ eik), ry i hi eis (eky ▸ eik), hpp]

theorem two_of_countP {S : List Str} (hnd : S.Nodup) {f : Str → Bool} (h2 : 2 ≤ S.countP f) :
    ∃ y y', y ∈ S ∧ y' ∈ S ∧ y ≠ y' ∧ f y = true ∧ f y' = true := by
  rw [List.countP_eq_length_filter] at h2
  have hnd' : (S.filter f).Nodup := hnd.filter f
  match hL : S.filter f, h2, hnd' with
  | y :: y' :: _, _, hnd' =>
    have m1 : y ∈ S.filter f := by rw [hL]; simp
    have m2 : y' ∈ S.filter f := by rw [hL]; simp
    rw [List.mem_filter] at m1 m2
    refine ⟨y, y', m1.1, m2.1, ?_, m1.2, m2.2⟩
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
    exact hnd'.1.1

include h Sh in
/-- The symbol `ps a k` occurs at `ρ k` in two strings of the class of `a`, and in `L_a`. -/
theorem Shape.freq_ps {a : Nat} (ha : a ∈ T) {k : Nat} (hk : k < 4) (hks : k ≠ s) :
    freq S (ρ k) (ps a k) = 2 + S.countP (inL p ρ s T ps a) := by
  have fa := (Sh.hTf a ha).2
  -- the class of `a` has exactly one string with `o k` at `ρ k`
  obtain ⟨x0, hx0, px0, -, ox0, -⟩ := Sh.cls a ha k hk hks
  have c1 : S.countP (fun x => decide (sym x p = a) && decide (sym x (ρ k) = o k)) = 1 := by
    rw [List.countP_eq_length_filter]
    apply length_one_of_all ((nodup_of_oddSet h).filter _) (x := x0)
    · exact List.mem_filter.2 ⟨hx0, by simp [px0, ox0]⟩
    · intro y hy
      obtain ⟨hy1, hy2⟩ := List.mem_filter.1 hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hy2
      exact (Sh.class_unique h hx0 hy1 (px0 ▸ ha) (by rw [hy2.1, px0]) hk hks ox0 hy2.2).symm
  -- every string of the class shows `o k` or `ps a k` at `ρ k`
  have two : ∀ x ∈ S, sym x p = a → sym x (ρ k) = o k ∨ sym x (ρ k) = ps a k := by
    intro x hx hxa
    obtain ⟨kx, hkx, kxs, -, ox, -, rx⟩ := Sh.class_mem hx (hxa ▸ ha)
    by_cases e : k = kx
    · subst e; exact Or.inl ox
    · rw [hxa] at rx; exact Or.inr (rx k hk hks e)
  have c2 : S.countP (fun x => decide (sym x p = a) && decide (sym x (ρ k) = ps a k)) = 2 := by
    have e1 := countP_and_not (fun x => decide (sym x p = a)) (fun x => decide (sym x (ρ k) = o k)) S
    have e2 : S.countP (fun x => decide (sym x p = a) && !decide (sym x (ρ k) = o k)) =
        S.countP (fun x => decide (sym x p = a) && decide (sym x (ρ k) = ps a k)) := by
      apply List.countP_congr; intro x hx
      by_cases hxa : sym x p = a
      · have hp := Sh.hps a ha k hk hks
        rcases two x hx hxa with e | e <;> simp [hxa, e, hp, Ne.symm hp]
      · simp [hxa]
    rw [← freq_eq_countP, fa, c1, e2] at e1
    omega
  -- the other strings with `ps a k` at `ρ k` are the strings of `L_a`
  have c3 : S.countP (fun x => !decide (sym x p = a) && decide (sym x (ρ k) = ps a k)) =
      S.countP (inL p ρ s T ps a) := by
    apply List.countP_congr; intro x hx
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      inL_iff]
    constructor
    · rintro ⟨hxa, hxk⟩
      have hxT : sym x p ∉ T := by
        intro hT
        obtain ⟨kx, hkx, kxs, -, ox, -, rx⟩ := Sh.class_mem hx hT
        by_cases e : k = kx
        · subst e; rw [ox] at hxk; exact Sh.hps a ha k hk hks hxk.symm
        · rw [rx k hk hks e] at hxk
          exact Sh.hpsd _ hT a ha hxa k hk hks hxk
      refine ⟨hxT, ?_⟩
      rcases Sh.hM x hx hxT a ha with hn | hy
      · exact absurd hxk (hn k hk hks)
      · exact hy
    · rintro ⟨hxT, hy⟩
      exact ⟨fun e => hxT (e ▸ ha), hy k hk hks⟩
  have e3 := countP_and_not (fun x => decide (sym x (ρ k) = ps a k)) (fun x => decide (sym x p = a)) S
  rw [freq_eq_countP]
  have e4 : S.countP (fun x => decide (sym x (ρ k) = ps a k) && !decide (sym x p = a)) =
      S.countP (fun x => !decide (sym x p = a) && decide (sym x (ρ k) = ps a k)) := by
    apply List.countP_congr; intro x _; simp [Bool.and_comm]
  have e5 : S.countP (fun x => decide (sym x (ρ k) = ps a k) && decide (sym x p = a)) =
      S.countP (fun x => decide (sym x p = a) && decide (sym x (ρ k) = ps a k)) := by
    apply List.countP_congr; intro x _; simp [Bool.and_comm]
  rw [e4, e5, c2, c3] at e3
  omega

include h Sh in
/-- The choice of `a` in Step 1: `L_a` has exactly one string, and it is not `z`. -/
theorem Shape.select (hn : n % 4 = 2) (hn6 : 6 ≤ n) (hS : S.length = 6 * (n - 2))
    (hnp : ∀ c, c < n → freq S p c ≠ 1) {z : Str} (hz : z ∈ S) (pz : freq S q1 (sym z q1) = 1) :
    ∃ a ∈ T, S.countP (inL p ρ s T ps a) = 1 ∧ inL p ρ s T ps a z = false := by
  have R := Sh.roles
  have hs := Sh.hs
  have hnd := nodup_of_oddSet h
  -- at most one `L_a` has two strings
  have big : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → 2 ≤ S.countP (inL p ρ s T ps a) →
      2 ≤ S.countP (inL p ρ s T ps b) → False := by
    intro a ha b hb hab h2a h2b
    obtain ⟨y, y', hy, hy', hne, fy, fy'⟩ := two_of_countP hnd h2a
    obtain ⟨w, w', hw, hw', hne', fw, fw'⟩ := two_of_countP hnd h2b
    exact Sh.inL_pair h hn hn6 hS ha hb hab hy hw fy fw (Sh.inL_two h hnp ha hy hy' hne fy fy')
      (Sh.inL_two h hnp hb hw hw' hne' fw fw')
  -- at most two `L_a` have an even number of strings
  obtain ⟨k0, hk0, k0s, -⟩ := lt_three_other' s s
  have even3 : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c →
      S.countP (inL p ρ s T ps a) % 2 = 0 → S.countP (inL p ρ s T ps b) % 2 = 0 →
      S.countP (inL p ρ s T ps c) % 2 = 0 → False := by
    intro a ha b hb c hc hab hac hbc ea eb ec
    have fa := Sh.freq_ps h ha hk0 k0s
    have fb := Sh.freq_ps h hb hk0 k0s
    have fc := Sh.freq_ps h hc hk0 k0s
    have lt : ∀ d ∈ T, ps d k0 < n := by
      intro d hd
      obtain ⟨x, hx, -, -, -, -, rx⟩ := Sh.cls d hd k0 hk0 k0s
      obtain ⟨k1, hk1, k1s, k10⟩ := lt_three_other' s k0
      obtain ⟨x1, hx1, -, -, -, -, rx1⟩ := Sh.cls d hd k1 hk1 k1s
      rw [← rx1 k0 hk0 k0s (Ne.symm k10)]; exact sym_lt_n h hx1 (R.hρ k0 hk0).1
    exact even_three h hn hn6 hS (R.hρ k0 hk0).1 (lt a ha) (lt b hb) (lt c hc)
      (Sh.hpsd a ha b hb hab k0 hk0 k0s) (Sh.hpsd a ha c hc hac k0 hk0 k0s)
      (Sh.hpsd b hb c hc hbc k0 hk0 k0s) (by omega) (by omega) (by omega)
  -- if `z` is in `L_a`, no other `L_b` has two strings
  have zIn : ∀ a ∈ T, inL p ρ s T ps a z = true → ∀ b ∈ T, b ≠ a →
      S.countP (inL p ρ s T ps b) ≤ 1 := by
    intro a ha hza b hb hba
    apply Classical.byContradiction; intro h2
    obtain ⟨y, y', hy, hy', hne, fy, fy'⟩ := two_of_countP (f := inL p ρ s T ps b) hnd (by omega)
    exact Sh.inL_pair h hn hn6 hS hb ha hba hy hz fy hza (Sh.inL_two h hnp hb hy hy' hne fy fy') pz
  -- `z` is in at most one `L_a`
  have zOne : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → inL p ρ s T ps a z = true →
      inL p ρ s T ps b z = true → False := by
    intro a ha b hb hab za zb
    rw [inL_iff] at za zb
    exact Sh.hpsd a ha b hb hab k0 hk0 k0s ((za.2 k0 hk0 k0s).symm.trans (zb.2 k0 hk0 k0s))
  obtain ⟨t0, t1, t2, t3, m0, m1, m2, m3, a01, a02, a03, a12, a13, a23⟩ := Sh.four
  apply Classical.byContradiction; intro hno
  have one : ∀ a ∈ T, S.countP (inL p ρ s T ps a) = 1 → inL p ρ s T ps a z = true := by
    intro a ha e
    cases hz' : inL p ρ s T ps a z
    · exact absurd ⟨a, ha, e, hz'⟩ hno
    · rfl
  generalize l0 : S.countP (inL p ρ s T ps t0) = ℓ0 at *
  generalize l1 : S.countP (inL p ρ s T ps t1) = ℓ1 at *
  generalize l2 : S.countP (inL p ρ s T ps t2) = ℓ2 at *
  generalize l3 : S.countP (inL p ρ s T ps t3) = ℓ3 at *
  have b01 := big t0 m0 t1 m1 a01; have b02 := big t0 m0 t2 m2 a02
  have b03 := big t0 m0 t3 m3 a03; have b12 := big t1 m1 t2 m2 a12
  have b13 := big t1 m1 t3 m3 a13; have b23 := big t2 m2 t3 m3 a23
  rw [l0, l1] at b01; rw [l0, l2] at b02; rw [l0, l3] at b03
  rw [l1, l2] at b12; rw [l1, l3] at b13; rw [l2, l3] at b23
  have e012 := even3 t0 m0 t1 m1 t2 m2 a01 a02 a12
  have e013 := even3 t0 m0 t1 m1 t3 m3 a01 a03 a13
  have e023 := even3 t0 m0 t2 m2 t3 m3 a02 a03 a23
  have e123 := even3 t1 m1 t2 m2 t3 m3 a12 a13 a23
  rw [l0, l1, l2] at e012; rw [l0, l1, l3] at e013; rw [l0, l2, l3] at e023; rw [l1, l2, l3] at e123
  have o0 := one t0 m0; have o1 := one t1 m1; have o2 := one t2 m2; have o3 := one t3 m3
  rw [l0] at o0; rw [l1] at o1; rw [l2] at o2; rw [l3] at o3
  by_cases z0 : inL p ρ s T ps t0 z = true
  · have c1 := zIn t0 m0 z0 t1 m1 (Ne.symm a01)
    have c2 := zIn t0 m0 z0 t2 m2 (Ne.symm a02)
    have c3 := zIn t0 m0 z0 t3 m3 (Ne.symm a03)
    rw [l1] at c1; rw [l2] at c2; rw [l3] at c3
    have n1 : ℓ1 ≠ 1 := fun e => zOne t0 m0 t1 m1 a01 z0 (o1 e)
    have n2 : ℓ2 ≠ 1 := fun e => zOne t0 m0 t2 m2 a02 z0 (o2 e)
    have n3 : ℓ3 ≠ 1 := fun e => zOne t0 m0 t3 m3 a03 z0 (o3 e)
    exact e123 (by omega) (by omega) (by omega)
  by_cases z1 : inL p ρ s T ps t1 z = true
  · have c0 := zIn t1 m1 z1 t0 m0 a01
    have c2 := zIn t1 m1 z1 t2 m2 (Ne.symm a12)
    have c3 := zIn t1 m1 z1 t3 m3 (Ne.symm a13)
    rw [l0] at c0; rw [l2] at c2; rw [l3] at c3
    have n0 : ℓ0 ≠ 1 := fun e => z0 (o0 e)
    have n2 : ℓ2 ≠ 1 := fun e => zOne t1 m1 t2 m2 a12 z1 (o2 e)
    have n3 : ℓ3 ≠ 1 := fun e => zOne t1 m1 t3 m3 a13 z1 (o3 e)
    exact e023 (by omega) (by omega) (by omega)
  by_cases z2 : inL p ρ s T ps t2 z = true
  · have c0 := zIn t2 m2 z2 t0 m0 a02
    have c1 := zIn t2 m2 z2 t1 m1 a12
    have c3 := zIn t2 m2 z2 t3 m3 (Ne.symm a23)
    rw [l0] at c0; rw [l1] at c1; rw [l3] at c3
    have n0 : ℓ0 ≠ 1 := fun e => z0 (o0 e)
    have n1 : ℓ1 ≠ 1 := fun e => z1 (o1 e)
    have n3 : ℓ3 ≠ 1 := fun e => zOne t2 m2 t3 m3 a23 z2 (o3 e)
    exact e013 (by omega) (by omega) (by omega)
  have n0 : ℓ0 ≠ 1 := fun e => z0 (o0 e)
  have n1 : ℓ1 ≠ 1 := fun e => z1 (o1 e)
  have n2 : ℓ2 ≠ 1 := fun e => z2 (o2 e)
  by_cases z3 : inL p ρ s T ps t3 z = true
  · have c0 := zIn t3 m3 z3 t0 m0 a03
    have c1 := zIn t3 m3 z3 t1 m1 a13
    have c2 := zIn t3 m3 z3 t2 m2 a23
    rw [l0] at c0; rw [l1] at c1; rw [l2] at c2
    exact e012 (by omega) (by omega) (by omega)
  have n3 : ℓ3 ≠ 1 := fun e => z3 (o3 e)
  -- all four are `0` or at least `2`, and at most one is at least `2`
  by_cases g0 : 2 ≤ ℓ0
  · have q1' : ℓ1 < 2 := Nat.lt_of_not_le fun h' => b01 g0 h'
    have q2' : ℓ2 < 2 := Nat.lt_of_not_le fun h' => b02 g0 h'
    have q3' : ℓ3 < 2 := Nat.lt_of_not_le fun h' => b03 g0 h'
    exact e123 (by omega) (by omega) (by omega)
  · by_cases g1 : 2 ≤ ℓ1
    · have q2' : ℓ2 < 2 := Nat.lt_of_not_le fun h' => b12 g1 h'
      have q3' : ℓ3 < 2 := Nat.lt_of_not_le fun h' => b13 g1 h'
      exact e023 (by omega) (by omega) (by omega)
    · by_cases g2 : 2 ≤ ℓ2
      · have q3' : ℓ3 < 2 := Nat.lt_of_not_le fun h' => b23 g2 h'
        exact e013 (by omega) (by omega) (by omega)
      · exact e012 (by omega) (by omega) (by omega)

/-! ## The new strings of Step 1 -/

/-- The four places in roles `2, 3, 4, 5`, listed as `s, j1, j2, j3`. -/
theorem sum4_perm (g : Nat → Nat) {s j1 j2 j3 : Nat} (hs : s < 4) (h1 : j1 < 4) (h2 : j2 < 4)
    (h3 : j3 < 4) (d1 : j1 ≠ s) (d2 : j2 ≠ s) (d3 : j3 ≠ s) (d12 : j1 ≠ j2) (d13 : j1 ≠ j3)
    (d23 : j2 ≠ j3) : sumTo g 4 = g s + g j1 + g j2 + g j3 := by
  simp only [sumTo]
  rcases (by omega : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : j1 = 0 ∨ j1 = 1 ∨ j1 = 2 ∨ j1 = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : j2 = 0 ∨ j2 = 1 ∨ j2 = 2 ∨ j2 = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : j3 = 0 ∨ j3 = 1 ∨ j3 = 2 ∨ j3 = 3) with rfl | rfl | rfl | rfl <;>
    simp at d1 d2 d3 d12 d13 d23 ⊢ <;> omega

/-- The places where a string shows a symbol that the copies in Step 1 replace. -/
def spec (p : Nat) (ρ : Nat → Nat) (a : Nat) (ps : Nat → Nat → Nat) (j1 j2 j3 : Nat)
    (j v : Nat) : Bool :=
  (j == p && v == a) || (j == ρ j1 && v == ps a j1) || (j == ρ j2 && v == ps a j2) ||
    (j == ρ j3 && v == ps a j3)

/-- The copy of `x` with these symbols replaced by `c`. -/
def sig (p : Nat) (ρ : Nat → Nat) (a : Nat) (ps : Nat → Nat → Nat) (j1 j2 j3 : Nat) (c : Nat)
    (x : Str) : Str :=
  (List.range 6).map fun j => if spec p ρ a ps j1 j2 j3 j (sym x j) then c else sym x j

theorem sym_range6 (f : Nat → Nat) {j : Nat} (hj : j < 6) : sym ((List.range 6).map f) j = f j := by
  simp [sym, List.getD_eq_getElem?_getD, hj]

theorem sig_length (p : Nat) (ρ : Nat → Nat) (a : Nat) (ps : Nat → Nat → Nat) (j1 j2 j3 c : Nat)
    (x : Str) : (sig p ρ a ps j1 j2 j3 c x).length = 6 := by simp [sig]

theorem sym_sig (p : Nat) (ρ : Nat → Nat) (a : Nat) (ps : Nat → Nat → Nat) (j1 j2 j3 c : Nat)
    (x : Str) {j : Nat} (hj : j < 6) :
    sym (sig p ρ a ps j1 j2 j3 c x) j =
      if spec p ρ a ps j1 j2 j3 j (sym x j) then c else sym x j := by
  unfold sig; rw [sym_range6 _ hj]

end step1

/-! ## Agreements of the copies -/

section copies
variable {p : Nat} {ρ : Nat → Nat} {a : Nat} {ps : Nat → Nat → Nat} {j1 j2 j3 : Nat}

/-- An indicator sum over the six places. -/
abbrev isum (f : Nat → Bool) : Nat := sumTo (fun j => if f j then 1 else 0) 6

theorem agr_eq_isum (x y : Str) : agr x y = isum fun j => decide (sym x j = sym y j) := by
  unfold agr isum; apply sumTo_congr; intro j _; simp

/-- Two copies with the same new symbol are as far apart as the originals. -/
theorem agr_sig_same (huniq : ∀ j v v', spec p ρ a ps j1 j2 j3 j v = true →
      spec p ρ a ps j1 j2 j3 j v' = true → v = v') {n c : Nat} (hc : n ≤ c) {x y : Str}
    (hx : ∀ j, j < 6 → sym x j < n) (hy : ∀ j, j < 6 → sym y j < n) :
    agr (sig p ρ a ps j1 j2 j3 c x) (sig p ρ a ps j1 j2 j3 c y) = agr x y := by
  unfold agr; apply sumTo_congr; intro j hj
  rw [sym_sig _ _ _ _ _ _ _ _ _ hj, sym_sig _ _ _ _ _ _ _ _ _ hj]
  have := hx j hj; have := hy j hj
  cases ex : spec p ρ a ps j1 j2 j3 j (sym x j) <;> cases ey : spec p ρ a ps j1 j2 j3 j (sym y j)
  · rfl
  · have : ¬ (sym x j = sym y j) := fun e => by rw [e] at ex; rw [ex] at ey; cases ey
    have : ¬ (sym x j = c) := by omega
    simp [*]
  · have : ¬ (sym x j = sym y j) := fun e => by rw [e] at ex; rw [ex] at ey; cases ey
    have : ¬ (c = sym y j) := by omega
    simp [*]
  · simp [huniq j _ _ ex ey]

/-- Copies with different new symbols: their agreement drops by the number of places where both
originals show a replaced symbol. -/
theorem agr_sig_diff {n c c' : Nat} (hc : n ≤ c) (hc' : n ≤ c') (hcc : c ≠ c') {x y : Str}
    (hx : ∀ j, j < 6 → sym x j < n) (hy : ∀ j, j < 6 → sym y j < n)
    (huniq : ∀ j v v', spec p ρ a ps j1 j2 j3 j v = true →
      spec p ρ a ps j1 j2 j3 j v' = true → v = v') :
    agr (sig p ρ a ps j1 j2 j3 c x) (sig p ρ a ps j1 j2 j3 c' y) +
      isum (fun j => spec p ρ a ps j1 j2 j3 j (sym x j) && spec p ρ a ps j1 j2 j3 j (sym y j)) =
      agr x y := by
  unfold agr isum; rw [← sumTo_add]; apply sumTo_congr; intro j hj
  dsimp only
  rw [sym_sig _ _ _ _ _ _ _ _ _ hj, sym_sig _ _ _ _ _ _ _ _ _ hj]
  have := hx j hj; have := hy j hj
  by_cases ex : spec p ρ a ps j1 j2 j3 j (sym x j) = true <;>
    by_cases ey : spec p ρ a ps j1 j2 j3 j (sym y j) = true
  · simp [ex, ey, huniq j _ _ ex ey, hcc]
  · have : ¬ (sym x j = sym y j) := fun e => by rw [e] at ex; exact ey ex
    have : ¬ (c = sym y j) := by omega
    simp [ex, ey, *]
  · have : ¬ (sym x j = sym y j) := fun e => by rw [e] at ex; exact ex ey
    have : ¬ (sym x j = c') := by omega
    simp [ex, ey, *]
  · simp [ex, ey]

/-- A copy and an original string. -/
theorem agr_sig_old {n c : Nat} (hc : n ≤ c) {x y : Str} (hy : ∀ j, j < 6 → sym y j < n) :
    agr (sig p ρ a ps j1 j2 j3 c x) y +
      isum (fun j => spec p ρ a ps j1 j2 j3 j (sym x j) && decide (sym x j = sym y j)) =
      agr x y := by
  unfold agr isum; rw [← sumTo_add]; apply sumTo_congr; intro j hj
  dsimp only
  rw [sym_sig _ _ _ _ _ _ _ _ _ hj]
  have := hy j hj
  by_cases ex : spec p ρ a ps j1 j2 j3 j (sym x j) = true
  · have : ¬ (c = sym y j) := by omega
    simp only [ex, ite_true, this, ite_false, Bool.true_and, decide_eq_true_eq, Nat.zero_add]
  · simp [ex]

/-- A copy and a copy of a string `z` with a new symbol at a place `q` where nothing is replaced. -/
theorem agr_sig_zcopy {n c c' q : Nat} (hc : n ≤ c) (hc' : n ≤ c') {x z : Str}
    (hx : ∀ j, j < 6 → sym x j < n) (hz : ∀ j, j < 6 → sym z j < n) (hq : q < 6)
    (hzl : q < z.length) (hspec : ∀ v, spec p ρ a ps j1 j2 j3 q v = false)
    (hxz : sym x q ≠ sym z q)
    (hshare : ∀ j, j < 6 → spec p ρ a ps j1 j2 j3 j (sym x j) = true → sym x j ≠ sym z j) :
    agr (sig p ρ a ps j1 j2 j3 c x) (z.set q c') = agr x z := by
  unfold agr; apply sumTo_congr; intro j hj
  rw [sym_sig _ _ _ _ _ _ _ _ _ hj]
  have := hx j hj; have := hz j hj
  by_cases ejq : j = q
  · subst ejq
    rw [hspec, sym_set_self hzl]
    have : ¬ (sym x j = c') := by omega
    simp [*]
  · rw [sym_set_ne z (Ne.symm ejq)]
    cases ex : spec p ρ a ps j1 j2 j3 j (sym x j)
    · simp
    · have h1 := hshare j hj ex
      have : ¬ (c = sym z j) := by omega
      simp [*]

end copies

/-! ## Step 1 -/

theorem beq_false {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases e : a == b
  · rfl
  · exact absurd (beq_iff_eq.1 e) h

theorem beq_dec (v a : Nat) : (v == a) = decide (v = a) := by
  by_cases h : v = a
  · subst h; simp
  · rw [beq_false h]; simp [h]

theorem odd_of_agr {u v : Str} (hu : u.length = 6) (hv : v.length = 6) (ha : agr u v % 2 = 1) :
    dist u v % 2 = 1 := by
  have := dist_agr hu hv; omega

/-- The four strings that are copied in Step 1. -/
def bsel (x1 x2 x3 w : Str) (m : Nat) : Str :=
  if m = 0 then x1 else if m = 1 then x2 else if m = 2 then x3 else w

/-- The twelve new strings of Step 1. -/
def nw (n q1 q5 : Nat) (z z' : Str) (sg : Nat → Str → Str) (bs : Nat → Str) (i : Nat) : Str :=
  if i = 0 then z.set q1 n else if i = 1 then z.set q1 (n + 1) else
  if i = 2 then z'.set q5 n else if i = 3 then z'.set q5 (n + 1) else
  sg (n + (i - 4) % 2) (bs ((i - 4) / 2))

set_option maxHeartbeats 8000000 in
/-- The end of Step 1: with all these facts, the collection grows by twelve strings over two new
symbols, against Theorem 4 (ii). -/
theorem step1_final {n : Nat} {S : List Str} (h : OddSet n 6 S) (hn : n % 4 = 2) (hn10 : 10 ≤ n)
    (hS : S.length = 6 * (n - 2)) {p q1 : Nat} {ρ : Nat → Nat} {s a j1 j2 j3 : Nat}
    {ps : Nat → Nat → Nat} (R : Roles p q1 ρ) (hs : s < 4) {z z' x1 x2 x3 w : Str}
    (hz : z ∈ S) (hz' : z' ∈ S) (hb : ∀ m, m < 4 → bsel x1 x2 x3 w m ∈ S)
    (pz : freq S q1 (sym z q1) = 1) (pz' : freq S (ρ s) (sym z' (ρ s)) = 1) (hzz : z ≠ z')
    (huniq : ∀ j v v', spec p ρ a ps j1 j2 j3 j v = true → spec p ρ a ps j1 j2 j3 j v' = true →
      v = v')
    (sq : ∀ v, spec p ρ a ps j1 j2 j3 q1 v = false)
    (s5 : ∀ v, spec p ρ a ps j1 j2 j3 (ρ s) v = false)
    (cnt : ∀ m m', m < 4 → m' < 4 →
      isum (fun j => spec p ρ a ps j1 j2 j3 j (sym (bsel x1 x2 x3 w m) j) &&
        spec p ρ a ps j1 j2 j3 j (sym (bsel x1 x2 x3 w m') j)) = if m = m' then 3 else 2)
    (noSpec : ∀ y ∈ S, (∀ m, m < 4 → y ≠ bsel x1 x2 x3 w m) → ∀ j, j < 6 →
      spec p ρ a ps j1 j2 j3 j (sym y j) = false)
    (zB : ∀ m, m < 4 → z ≠ bsel x1 x2 x3 w m) (zB' : ∀ m, m < 4 → z' ≠ bsel x1 x2 x3 w m)
    (bdist : ∀ m m', m < 4 → m' < 4 → m ≠ m' → bsel x1 x2 x3 w m ≠ bsel x1 x2 x3 w m') :
    False := by
  have ρs := R.hρ s hs
  have hq1 := R.hq1
  have q5 : ρ s < 6 := ρs.1
  have qq : q1 ≠ ρ s := Ne.symm ρs.2.2
  have lz := (h.1 z hz).1
  have lz' := (h.1 z' hz').1
  have lt : ∀ y ∈ S, ∀ j, j < 6 → sym y j < n := fun y hy j hj => sym_lt_n h hy hj
  -- agreements of a copy with an original string
  have spec_eq : ∀ x y, (∀ j, (spec p ρ a ps j1 j2 j3 j (sym x j) &&
      decide (sym x j = sym y j)) = (spec p ρ a ps j1 j2 j3 j (sym x j) &&
      spec p ρ a ps j1 j2 j3 j (sym y j))) := by
    intro x y j
    by_cases ex : spec p ρ a ps j1 j2 j3 j (sym x j) = true
    · by_cases e : sym x j = sym y j
      · rw [← e]; simp [ex]
      · cases ey : spec p ρ a ps j1 j2 j3 j (sym y j)
        · simp [ex, e]
        · exact absurd (huniq j _ _ ex ey) e
    · simp at ex; simp [ex]
  have oldB : ∀ m, m < 4 → ∀ c, n ≤ c → ∀ y ∈ S,
      agr (sig p ρ a ps j1 j2 j3 c (bsel x1 x2 x3 w m)) y % 2 = 1 := by
    intro m hm c hc y hy
    have e := agr_sig_old (p := p) (ρ := ρ) (a := a) (ps := ps) (j1 := j1) (j2 := j2) (j3 := j3)
      (x := bsel x1 x2 x3 w m) hc (lt y hy)
    by_cases hyB : ∃ m', m' < 4 ∧ y = bsel x1 x2 x3 w m'
    · obtain ⟨m', hm', rfl⟩ := hyB
      have e2 : isum (fun j => spec p ρ a ps j1 j2 j3 j (sym (bsel x1 x2 x3 w m) j) &&
          decide (sym (bsel x1 x2 x3 w m) j = sym (bsel x1 x2 x3 w m') j)) =
          if m = m' then 3 else 2 := by
        rw [← cnt m m' hm hm']; unfold isum; apply sumTo_congr; intro j _; dsimp only; simp only [spec_eq]
      rw [e2] at e
      by_cases emm : m = m'
      · subst emm
        have := dist_agr (h.1 _ (hb m hm)).1 (h.1 _ (hb m hm)).1
        rw [dist_self] at this; simp at e; omega
      · have := agr_odd h (hb m hm) (hb m' hm') (bdist m m' hm hm' emm)
        simp [emm] at e; omega
    · have hyB' : ∀ m', m' < 4 → y ≠ bsel x1 x2 x3 w m' := fun m' hm' e' => hyB ⟨m', hm', e'⟩
      have e2 : isum (fun j => spec p ρ a ps j1 j2 j3 j (sym (bsel x1 x2 x3 w m) j) &&
          decide (sym (bsel x1 x2 x3 w m) j = sym y j)) = 0 := by
        unfold isum; apply sumTo_zero; intro j hj
        dsimp only; simp only [spec_eq, noSpec y hy hyB' j hj]; simp
      rw [e2] at e
      have := agr_odd h (hb m hm) hy (fun e' => hyB' m hm e'.symm)
      omega
  -- the new strings
  let sg := sig p ρ a ps j1 j2 j3
  let bs := bsel x1 x2 x3 w
  have nwl : ∀ i, i < 12 → (nw n q1 (ρ s) z z' sg bs i).length = 6 := by
    intro i hi
    unfold nw
    split; · simp [lz]
    split; · simp [lz]
    split; · simp [lz']
    split; · simp [lz']
    exact sig_length _ _ _ _ _ _ _ _ _
  have nws : ∀ i, i < 12 → ∀ c ∈ nw n q1 (ρ s) z z' sg bs i, c < n + 2 := by
    intro i hi c hc
    unfold nw at hc
    have old : ∀ y ∈ S, ∀ v ∈ y, v < n + 2 := fun y hy v hv => by
      have := (h.1 y hy).2 v hv; omega
    split at hc
    · rcases List.mem_or_eq_of_mem_set hc with h' | h'
      · exact old z hz c h'
      · omega
    split at hc
    · rcases List.mem_or_eq_of_mem_set hc with h' | h'
      · exact old z hz c h'
      · omega
    split at hc
    · rcases List.mem_or_eq_of_mem_set hc with h' | h'
      · exact old z' hz' c h'
      · omega
    split at hc
    · rcases List.mem_or_eq_of_mem_set hc with h' | h'
      · exact old z' hz' c h'
      · omega
    · simp only [sg, sig, List.mem_map, List.mem_range] at hc
      obtain ⟨j, hj, rfl⟩ := hc
      have hbm : bs ((i - 4) / 2) ∈ S := hb _ (by omega)
      split
      · omega
      · have := lt _ hbm j hj; omega
  have hbS : ∀ m, m < 4 → bs m ∈ S := hb
  have lb : ∀ m, m < 4 → (bs m).length = 6 := fun m hm => (h.1 _ (hb m hm)).1
  have zq : ∀ y ∈ S, y ≠ z → sym y q1 ≠ sym z q1 := fun y hy hyz e => hyz (private_unique hz pz hy e)
  have zq' : ∀ y ∈ S, y ≠ z' → sym y (ρ s) ≠ sym z' (ρ s) :=
    fun y hy hyz e => hyz (private_unique hz' pz' hy e)
  have zlt := lt z hz
  have zlt' := lt z' hz'
  -- distances between a copy of `z` or `z'` and a copy of a string of `B_a`
  have zsig : ∀ c c' m, n ≤ c → n ≤ c' → m < 4 → dist (z.set q1 c) (sg c' (bs m)) % 2 = 1 := by
    intro c c' m hc hc' hm
    rw [dist_comm]
    apply odd_of_agr (sig_length _ _ _ _ _ _ _ _ _) (by simp [lz])
    rw [agr_sig_zcopy hc' hc (lt _ (hbS m hm)) zlt hq1 (by rw [lz]; exact hq1) sq
      (zq _ (hbS m hm) (fun e => zB m hm e.symm)) fun j hj ex e => by
        rw [e] at ex; rw [noSpec z hz zB j hj] at ex; cases ex]
    exact agr_odd h (hbS m hm) hz fun e => zB m hm e.symm
  have zsig' : ∀ c c' m, n ≤ c → n ≤ c' → m < 4 → dist (z'.set (ρ s) c) (sg c' (bs m)) % 2 = 1 := by
    intro c c' m hc hc' hm
    rw [dist_comm]
    apply odd_of_agr (sig_length _ _ _ _ _ _ _ _ _) (by simp [lz'])
    rw [agr_sig_zcopy hc' hc (lt _ (hbS m hm)) zlt' q5 (by rw [lz']; exact q5) s5
      (zq' _ (hbS m hm) (fun e => zB' m hm e.symm)) fun j hj ex e => by
        rw [e] at ex; rw [noSpec z' hz' zB' j hj] at ex; cases ex]
    exact agr_odd h (hbS m hm) hz' fun e => zB' m hm e.symm
  -- distances between two copies of strings of `B_a`
  have sigsig : ∀ m m' t t', m < 4 → m' < 4 → t < 2 → t' < 2 → (m ≠ m' ∨ t ≠ t') →
      dist (sg (n + t) (bs m)) (sg (n + t') (bs m')) % 2 = 1 := by
    intro m m' t t' hm hm' ht ht' hne
    apply odd_of_agr (sig_length _ _ _ _ _ _ _ _ _) (sig_length _ _ _ _ _ _ _ _ _)
    by_cases ett : t = t'
    · subst ett
      have hmm : m ≠ m' := by omega
      rw [agr_sig_same huniq (by omega) (lt _ (hbS m hm)) (lt _ (hbS m' hm'))]
      exact agr_odd h (hbS m hm) (hbS m' hm') (bdist m m' hm hm' hmm)
    · have e := agr_sig_diff (n := n) (c := n + t) (c' := n + t') (by omega) (by omega) (by omega)
        (lt _ (hbS m hm)) (lt _ (hbS m' hm')) huniq
      rw [cnt m m' hm hm'] at e
      by_cases emm : m = m'
      · subst emm
        have := dist_agr (lb m hm) (lb m hm)
        rw [dist_self] at this; simp at e; omega
      · have := agr_odd h (hbS m hm) (hbS m' hm') (bdist m m' hm hm' emm)
        simp [emm] at e; omega
  have newPair : ∀ i j, i < 12 → j < 12 → i < j →
      dist (nw n q1 (ρ s) z z' sg bs i) (nw n q1 (ρ s) z z' sg bs j) % 2 = 1 := by
    intro i j hi hj hij
    have zz : dist z z' % 2 = 1 := odd_of_mem h hz hz' hzz
    have d1 : sym z' q1 ≠ sym z q1 := zq z' hz' (Ne.symm hzz)
    have d2 : sym z (ρ s) ≠ sym z' (ρ s) := zq' z hz hzz
    have zq1 := zlt q1 hq1
    have zq5 := zlt' (ρ s) q5
    have z'q1 := zlt' q1 hq1
    have zs5 := zlt (ρ s) q5
    have setset : ∀ c c', n ≤ c → n ≤ c' → dist (z.set q1 c) (z'.set (ρ s) c') % 2 = 1 := by
      intro c c' hc hc'
      rw [dist_set_set qq (by rw [lz, lz']) (by rw [lz]; exact hq1) (by rw [lz]; exact q5) d1
        (by omega) d2 (by omega)]
      exact zz
    unfold nw
    by_cases i0 : i = 0
    · subst i0
      by_cases j1' : j = 1
      · subst j1'; simp
        rw [dist_set_two (by rw [lz]; exact hq1) (by omega) (by omega)]
      by_cases j2' : j = 2
      · subst j2'; simp; exact setset n n (by omega) (by omega)
      by_cases j3' : j = 3
      · subst j3'; simp; exact setset n (n + 1) (by omega) (by omega)
      simp [j1', j2', j3', show j ≠ 0 by omega]
      exact zsig n _ _ (by omega) (by omega) (by omega)
    by_cases i1 : i = 1
    · subst i1
      by_cases j2' : j = 2
      · subst j2'; simp; exact setset (n + 1) n (by omega) (by omega)
      by_cases j3' : j = 3
      · subst j3'; simp; exact setset (n + 1) (n + 1) (by omega) (by omega)
      simp [j2', j3', show j ≠ 0 by omega, show j ≠ 1 by omega]
      exact zsig (n + 1) _ _ (by omega) (by omega) (by omega)
    by_cases i2 : i = 2
    · subst i2
      by_cases j3' : j = 3
      · subst j3'; simp
        rw [dist_set_two (by rw [lz']; exact q5) (by omega) (by omega)]
      simp [j3', show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega]
      exact zsig' n _ _ (by omega) (by omega) (by omega)
    by_cases i3 : i = 3
    · subst i3
      simp [show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega, show j ≠ 3 by omega]
      exact zsig' (n + 1) _ _ (by omega) (by omega) (by omega)
    simp [i0, i1, i2, i3, show j ≠ 0 by omega, show j ≠ 1 by omega, show j ≠ 2 by omega,
      show j ≠ 3 by omega]
    exact sigsig _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have cross : ∀ u ∈ S, ∀ j, j < 12 → dist u (nw n q1 (ρ s) z z' sg bs j) % 2 = 1 := by
    intro u hu j hj
    unfold nw
    by_cases j0 : j = 0
    · subst j0; simp; exact dist_new_copy h hz hu hq1 (by omega) pz
    by_cases j1' : j = 1
    · subst j1'; simp; exact dist_new_copy h hz hu hq1 (by omega) pz
    by_cases j2' : j = 2
    · subst j2'; simp; exact dist_new_copy h hz' hu q5 (by omega) pz'
    by_cases j3' : j = 3
    · subst j3'; simp; exact dist_new_copy h hz' hu q5 (by omega) pz'
    simp [j0, j1', j2', j3']
    rw [dist_comm]
    exact odd_of_agr (sig_length _ _ _ _ _ _ _ _ _) (h.1 u hu).1
      (oldB _ (by omega) _ (by omega) u hu)
  have hS' : OddSet (n + 2) 6 (S ++ (List.range 12).map (nw n q1 (ρ s) z z' sg bs)) := by
    constructor
    · intro u hu
      rcases List.mem_append.1 hu with hu | hu
      · exact ⟨(h.1 u hu).1, fun c hc => by have := (h.1 u hu).2 c hc; omega⟩
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hu
        have hi' := List.mem_range.1 hi
        exact ⟨nwl i hi', nws i hi'⟩
    · rw [List.pairwise_append]
      refine ⟨h.2, ?_, ?_⟩
      · rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ (List.pairwise_lt_range (n := 12))
        intro i j hi hj hij
        exact newPair i j (List.mem_range.1 hi) (List.mem_range.1 hj) hij
      · intro u hu v hv
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hv
        exact cross u hu j (List.mem_range.1 hj)
  have hlen : (S ++ (List.range 12).map (nw n q1 (ρ s) z z' sg bs)).length = 6 * n := by
    simp only [List.length_append, List.length_map, List.length_range, hS]; omega
  obtain ⟨k, hk⟩ : ∃ k, n + 2 = 4 * k := ⟨(n + 2) / 4, by omega⟩
  rw [hk] at hS'
  have := upper_four_two k 6 (by omega) (by decide) _ hS'
  rw [hlen] at this
  omega


/-- The replaced symbols, place by place. -/
theorem step1_specs {p q1 : Nat} {ρ : Nat → Nat} {s a j1 j2 j3 : Nat} {ps : Nat → Nat → Nat}
    (R : Roles p q1 ρ) (hs : s < 4) (hj1 : j1 < 4) (hj2 : j2 < 4) (hj3 : j3 < 4) (j1s : j1 ≠ s)
    (j2s : j2 ≠ s) (j3s : j3 ≠ s) (j12 : j1 ≠ j2) (j13 : j1 ≠ j3) (j23 : j2 ≠ j3) :
    (∀ v, spec p ρ a ps j1 j2 j3 p v = decide (v = a)) ∧
    (∀ v, spec p ρ a ps j1 j2 j3 q1 v = false) ∧
    (∀ v, spec p ρ a ps j1 j2 j3 (ρ s) v = false) ∧
    (∀ v, spec p ρ a ps j1 j2 j3 (ρ j1) v = decide (v = ps a j1)) ∧
    (∀ v, spec p ρ a ps j1 j2 j3 (ρ j2) v = decide (v = ps a j2)) ∧
    (∀ v, spec p ρ a ps j1 j2 j3 (ρ j3) v = decide (v = ps a j3)) ∧
    (∀ j v v', spec p ρ a ps j1 j2 j3 j v = true → spec p ρ a ps j1 j2 j3 j v' = true → v = v') := by
  have pq := R.hpq
  have ρs := R.hρ s hs
  have ρ1 := R.hρ j1 hj1
  have ρ2 := R.hρ j2 hj2
  have ρ3 := R.hρ j3 hj3
  have i1s : ρ j1 ≠ ρ s := fun e => j1s (R.hinj _ _ hj1 hs e)
  have i2s : ρ j2 ≠ ρ s := fun e => j2s (R.hinj _ _ hj2 hs e)
  have i3s : ρ j3 ≠ ρ s := fun e => j3s (R.hinj _ _ hj3 hs e)
  have i12 : ρ j1 ≠ ρ j2 := fun e => j12 (R.hinj _ _ hj1 hj2 e)
  have i13 : ρ j1 ≠ ρ j3 := fun e => j13 (R.hinj _ _ hj1 hj3 e)
  have i23 : ρ j2 ≠ ρ j3 := fun e => j23 (R.hinj _ _ hj2 hj3 e)
  refine ⟨fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, fun v => ?_, ?_⟩
  · simp only [spec, beq_self_eq_true, Bool.true_and, beq_false (Ne.symm ρ1.2.1),
      beq_false (Ne.symm ρ2.2.1), beq_false (Ne.symm ρ3.2.1), Bool.false_and, Bool.or_false,
      beq_dec]
  · simp only [spec, beq_false pq, beq_false (Ne.symm ρ1.2.2), beq_false (Ne.symm ρ2.2.2),
      beq_false (Ne.symm ρ3.2.2), Bool.false_and, Bool.or_false]
  · simp only [spec, beq_false ρs.2.1, beq_false (Ne.symm i1s), beq_false (Ne.symm i2s),
      beq_false (Ne.symm i3s), Bool.false_and, Bool.or_false]
  · simp only [spec, beq_self_eq_true, Bool.true_and, beq_false ρ1.2.1, beq_false i12,
      beq_false i13, Bool.false_and, Bool.or_false, Bool.false_or, beq_dec]
  · simp only [spec, beq_self_eq_true, Bool.true_and, beq_false ρ2.2.1, beq_false (Ne.symm i12),
      beq_false i23, Bool.false_and, Bool.or_false, Bool.false_or, beq_dec]
  · simp only [spec, beq_self_eq_true, Bool.true_and, beq_false ρ3.2.1, beq_false (Ne.symm i13),
      beq_false (Ne.symm i23), Bool.false_and, Bool.or_false, Bool.false_or, beq_dec]
  · intro j v v' e e'
    simp only [spec, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at e e'
    rcases e with ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;>
    rcases e' with ((⟨e1', rfl⟩ | ⟨e1', rfl⟩) | ⟨e1', rfl⟩) | ⟨e1', rfl⟩ <;>
      first | rfl | (exfalso; omega) | skip
    all_goals first
      | exact absurd e1' (by intro h'; exact ρ1.2.1 h')
      | exact absurd e1' (by intro h'; exact ρ1.2.1 h'.symm)
      | exact absurd e1' (by intro h'; exact ρ2.2.1 h')
      | exact absurd e1' (by intro h'; exact ρ2.2.1 h'.symm)
      | exact absurd e1' (by intro h'; exact ρ3.2.1 h')
      | exact absurd e1' (by intro h'; exact ρ3.2.1 h'.symm)
      | exact absurd e1' i12 | exact absurd e1' i12.symm
      | exact absurd e1' i13 | exact absurd e1' i13.symm
      | exact absurd e1' i23 | exact absurd e1' i23.symm

/-- The numbers of replaced places of the four strings, and of pairs of them. -/
theorem step1_cnt {p q1 : Nat} {ρ : Nat → Nat} {s a j1 j2 j3 : Nat} {ps : Nat → Nat → Nat}
    {o : Nat → Nat} (R : Roles p q1 ρ) (hs : s < 4) (hj1 : j1 < 4) (hj2 : j2 < 4) (hj3 : j3 < 4)
    (j1s : j1 ≠ s) (j2s : j2 ≠ s) (j3s : j3 ≠ s) (j12 : j1 ≠ j2) (j13 : j1 ≠ j3) (j23 : j2 ≠ j3)
    {x1 x2 x3 w : Str} (p1 : sym x1 p = a) (p2 : sym x2 p = a) (p3 : sym x3 p = a)
    (o1 : sym x1 (ρ j1) = o j1) (o2 : sym x2 (ρ j2) = o j2) (o3 : sym x3 (ρ j3) = o j3)
    (r12 : sym x1 (ρ j2) = ps a j2) (r13 : sym x1 (ρ j3) = ps a j3)
    (r21 : sym x2 (ρ j1) = ps a j1) (r23 : sym x2 (ρ j3) = ps a j3)
    (r31 : sym x3 (ρ j1) = ps a j1) (r32 : sym x3 (ρ j2) = ps a j2)
    (ps1 : ps a j1 ≠ o j1) (ps2 : ps a j2 ≠ o j2) (ps3 : ps a j3 ≠ o j3)
    (wa : sym w p ≠ a) (w1 : sym w (ρ j1) = ps a j1) (w2 : sym w (ρ j2) = ps a j2)
    (w3 : sym w (ρ j3) = ps a j3) :
    ∀ m m', m < 4 → m' < 4 →
      isum (fun j => spec p ρ a ps j1 j2 j3 j (sym (bsel x1 x2 x3 w m) j) &&
        spec p ρ a ps j1 j2 j3 j (sym (bsel x1 x2 x3 w m') j)) = if m = m' then 3 else 2 := by
  obtain ⟨sp, sq, s5, sj1, sj2, sj3, -⟩ := step1_specs (a := a) (ps := ps) R hs hj1 hj2 hj3 j1s j2s
    j3s j12 j13 j23
  have isum6 : ∀ f : Nat → Bool, isum f = (if f p then 1 else 0) + (if f q1 then 1 else 0) +
      (if f (ρ s) then 1 else 0) + (if f (ρ j1) then 1 else 0) + (if f (ρ j2) then 1 else 0) +
      (if f (ρ j3) then 1 else 0) := by
    intro f
    unfold isum
    rw [R.sum, sum4_perm (fun k => (if f (ρ k) then 1 else 0)) hs hj1 hj2 hj3 j1s j2s j3s j12 j13 j23]
    omega
  have ps1' : ¬ (o j1 = ps a j1) := fun e => ps1 e.symm
  have ps2' : ¬ (o j2 = ps a j2) := fun e => ps2 e.symm
  have ps3' : ¬ (o j3 = ps a j3) := fun e => ps3 e.symm
  intro m m' hm hm'
  rw [isum6]
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : m' = 0 ∨ m' = 1 ∨ m' = 2 ∨ m' = 3) with rfl | rfl | rfl | rfl <;>
    simp [bsel, sp, sq, s5, sj1, sj2, sj3, p1, p2, p3, o1, o2, o3, r12, r13, r21, r23, r31, r32,
      w1, w2, w3, wa, ps1', ps2', ps3']

/-- Strings outside `B_a` show none of the replaced symbols. -/
theorem step1_noSpec {n : Nat} {S : List Str} (h : OddSet n 6 S) {p q1 : Nat} {ρ : Nat → Nat}
    {s : Nat} {T : List Nat} {E o : Nat → Nat} {ps : Nat → Nat → Nat}
    (Sh : Shape n S p q1 ρ s T E o ps) {a : Nat} (ha : a ∈ T) {w : Str}
    (wuniq : ∀ y ∈ S, inL p ρ s T ps a y = true → y = w) {j1 j2 j3 : Nat} (hj1 : j1 < 4)
    (hj2 : j2 < 4) (hj3 : j3 < 4) (j1s : j1 ≠ s) (j2s : j2 ≠ s) (j3s : j3 ≠ s)
    (every : ∀ k, k < 4 → k ≠ s → k = j1 ∨ k = j2 ∨ k = j3) {x1 x2 x3 : Str} (hx1 : x1 ∈ S)
    (hx2 : x2 ∈ S) (hx3 : x3 ∈ S) (p1 : sym x1 p = a) (p2 : sym x2 p = a) (p3 : sym x3 p = a)
    (o1 : sym x1 (ρ j1) = o j1) (o2 : sym x2 (ρ j2) = o j2) (o3 : sym x3 (ρ j3) = o j3) :
    ∀ y ∈ S, (∀ m, m < 4 → y ≠ bsel x1 x2 x3 w m) → ∀ j, j < 6 →
      spec p ρ a ps j1 j2 j3 j (sym y j) = false := by
  intro y hy hnB j _
  have nB : y ≠ x1 ∧ y ≠ x2 ∧ y ≠ x3 ∧ y ≠ w :=
    ⟨hnB 0 (by omega), hnB 1 (by omega), hnB 2 (by omega), hnB 3 (by omega)⟩
  have pa : sym y p ≠ a := by
    intro e
    obtain ⟨k, hk, hks, -, ok, -⟩ := Sh.class_mem hy (e ▸ ha)
    rcases every k hk hks with rfl | rfl | rfl
    · exact nB.1 (Sh.class_unique h hx1 hy (p1 ▸ ha) (by rw [e, p1]) hk hks o1 ok).symm
    · exact nB.2.1 (Sh.class_unique h hx2 hy (p2 ▸ ha) (by rw [e, p2]) hk hks o2 ok).symm
    · exact nB.2.2.1 (Sh.class_unique h hx3 hy (p3 ▸ ha) (by rw [e, p3]) hk hks o3 ok).symm
  have pj : ∀ k, k < 4 → k ≠ s → sym y (ρ k) ≠ ps a k := by
    intro k hk hks e
    by_cases hT : sym y p ∈ T
    · obtain ⟨k', hk', hk's, -, ok', -, rk'⟩ := Sh.class_mem hy hT
      by_cases ekk : k = k'
      · rw [← ekk] at ok'; rw [ok'] at e; exact Sh.hps a ha k hk hks e.symm
      · rw [rk' k hk hks ekk] at e
        exact Sh.hpsd _ hT a ha pa k hk hks e
    · rcases Sh.hM y hy hT a ha with hn' | hy'
      · exact hn' k hk hks e
      · exact nB.2.2.2 (wuniq y hy (inL_iff.2 ⟨hT, hy'⟩))
  cases e : spec p ρ a ps j1 j2 j3 j (sym y j)
  · rfl
  · exfalso
    simp only [spec, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at e
    rcases e with ((⟨rfl, e⟩ | ⟨rfl, e⟩) | ⟨rfl, e⟩) | ⟨rfl, e⟩
    · exact pa e
    · exact pj j1 hj1 j1s e
    · exact pj j2 hj2 j2s e
    · exact pj j3 hj3 j3s e

set_option maxHeartbeats 4000000 in
/-- **Step 1.** Place 1 and place 5 do not both have private symbols. -/
theorem step1 {n : Nat} {S : List Str} (h : OddSet n 6 S) (hn : n % 4 = 2) (hn10 : 10 ≤ n)
    (hS : S.length = 6 * (n - 2)) {p q1 : Nat} {ρ : Nat → Nat} {s : Nat} {T : List Nat}
    {E o : Nat → Nat} {ps : Nat → Nat → Nat} (Sh : Shape n S p q1 ρ s T E o ps)
    (hnp : ∀ c, c < n → freq S p c ≠ 1) (h1 : ∃ c, c < n ∧ freq S q1 c = 1)
    (h5 : ∃ c, c < n ∧ freq S (ρ s) c = 1) : False := by
  have hn6 : 6 ≤ n := by omega
  have R := Sh.roles
  have hs := Sh.hs
  -- the strings with private symbols at `q1` and at `ρ s`
  obtain ⟨c1, hc1, fc1⟩ := h1
  obtain ⟨z, hz, hzc⟩ := countP_pos_mem (show 0 < S.countP fun x => decide (sym x q1 = c1) by
    rw [← freq_eq_countP]; omega)
  simp only [decide_eq_true_eq] at hzc
  have pz : freq S q1 (sym z q1) = 1 := by rw [hzc]; exact fc1
  obtain ⟨c5, hc5, fc5⟩ := h5
  obtain ⟨z', hz', hzc'⟩ := countP_pos_mem (show 0 < S.countP fun x => decide (sym x (ρ s) = c5) by
    rw [← freq_eq_countP]; omega)
  simp only [decide_eq_true_eq] at hzc'
  have pz' : freq S (ρ s) (sym z' (ρ s)) = 1 := by rw [hzc']; exact fc5
  have hzz : z ≠ z' := fun e => by
    subst e; exact lemma8d h hn hn10 hS hz R.hq1 (R.hρ s hs).1 (R.hρ s hs).2.2.symm pz pz'
  -- the class `a` and the string `w`
  obtain ⟨a, ha, hℓ, hza⟩ := Sh.select h hn hn6 hS hnp hz pz
  obtain ⟨w, hw, fw⟩ := countP_pos_mem (show 0 < S.countP (inL p ρ s T ps a) by omega)
  have wuniq : ∀ y ∈ S, inL p ρ s T ps a y = true → y = w :=
    fun y hy fy => countP_one_unique hℓ hy hw fy fw
  obtain ⟨w5, -⟩ := Sh.inL_form ha hw fw
  have fw' := inL_iff.1 fw
  -- the three strings of the class of `a`
  obtain ⟨j1, j2, j3, hj1, hj2, hj3, j1s, j2s, j3s, j12, j13, j23⟩ := three_others s
  have every : ∀ k, k < 4 → k ≠ s → k = j1 ∨ k = j2 ∨ k = j3 := by intro k hk hks; omega
  obtain ⟨x1, hx1, p1, e1, o1, s1, r1⟩ := Sh.cls a ha j1 hj1 j1s
  obtain ⟨x2, hx2, p2, e2, o2, s2, r2⟩ := Sh.cls a ha j2 hj2 j2s
  obtain ⟨x3, hx3, p3, e3, o3, s3, r3⟩ := Sh.cls a ha j3 hj3 j3s
  have ps1 := Sh.hps a ha j1 hj1 j1s
  have ps2 := Sh.hps a ha j2 hj2 j2s
  have ps3 := Sh.hps a ha j3 hj3 j3s
  have wa : sym w p ≠ a := fun e => fw'.1 (e ▸ ha)
  obtain ⟨-, sq, s5, -, -, -, huniq⟩ := step1_specs (a := a) (ps := ps) R hs hj1 hj2 hj3 j1s j2s
    j3s j12 j13 j23
  have cnt := step1_cnt (o := o) R hs hj1 hj2 hj3 j1s j2s j3s j12 j13 j23 p1 p2 p3 o1 o2 o3
    (r1 j2 hj2 j2s (Ne.symm j12)) (r1 j3 hj3 j3s (Ne.symm j13)) (r2 j1 hj1 j1s j12)
    (r2 j3 hj3 j3s (Ne.symm j23)) (r3 j1 hj1 j1s j13) (r3 j2 hj2 j2s j23) ps1 ps2 ps3 wa
    (fw'.2 j1 hj1 j1s) (fw'.2 j2 hj2 j2s) (fw'.2 j3 hj3 j3s)
  have noSpec := step1_noSpec (ps := ps) h Sh ha wuniq hj1 hj2 hj3 j1s j2s j3s every hx1 hx2 hx3
    p1 p2 p3 o1 o2 o3
  have hb : ∀ m, m < 4 → bsel x1 x2 x3 w m ∈ S := by
    intro m hm
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;> simp [bsel, *]
  have zB : ∀ m, m < 4 → z ≠ bsel x1 x2 x3 w m := by
    intro m hm e
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
      simp only [bsel] at e <;> simp at e <;> subst e
    · have := Sh.freqE hj1 j1s; rw [← e1, pz] at this; omega
    · have := Sh.freqE hj2 j2s; rw [← e2, pz] at this; omega
    · have := Sh.freqE hj3 j3s; rw [← e3, pz] at this; omega
    · rw [fw] at hza; cases hza
  have zB' : ∀ m, m < 4 → z' ≠ bsel x1 x2 x3 w m := by
    have := Sh.freqO
    intro m hm e
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
      simp only [bsel] at e <;> simp at e <;> subst e
    · rw [s1] at pz'; omega
    · rw [s2] at pz'; omega
    · rw [s3] at pz'; omega
    · rw [w5] at pz'; omega
  have bdist : ∀ m m', m < 4 → m' < 4 → m ≠ m' → bsel x1 x2 x3 w m ≠ bsel x1 x2 x3 w m' := by
    have n12 : x1 ≠ x2 := fun e => by rw [e, r2 j1 hj1 j1s j12] at o1; exact ps1 o1
    have n13 : x1 ≠ x3 := fun e => by rw [e, r3 j1 hj1 j1s j13] at o1; exact ps1 o1
    have n23 : x2 ≠ x3 := fun e => by rw [e, r3 j2 hj2 j2s j23] at o2; exact ps2 o2
    have n1w : x1 ≠ w := fun e => by rw [← e] at wa; exact wa p1
    have n2w : x2 ≠ w := fun e => by rw [← e] at wa; exact wa p2
    have n3w : x3 ≠ w := fun e => by rw [← e] at wa; exact wa p3
    intro m m' hm hm' hmm
    rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : m' = 0 ∨ m' = 1 ∨ m' = 2 ∨ m' = 3) with rfl | rfl | rfl | rfl <;>
      simp [bsel] at hmm ⊢ <;> first | assumption | exact Ne.symm (by assumption)
  exact step1_final h hn hn10 hS R hs hz hz' hb pz pz' hzz huniq sq s5 cnt noSpec zB zB' bdist

/-! ## Theorem 6 -/

/-- No odd collection of length 6 over `n ≡ 2 (mod 4)` symbols has `6 (n - 2)` strings, given the
three facts of Lemma 10 for it. -/
theorem no_six {n : Nat} {S : List Str} (h : OddSet n 6 S) (hn : n % 4 = 2) (hn10 : 10 ≤ n)
    (hS : S.length = 6 * (n - 2)) (H : L10 n S) : False := by
  obtain ⟨p, hp, hnp⟩ := lemma9 h hn hn10 hS
  obtain ⟨q1, ρ, s, T, E, o, ps, Sh⟩ := shape_of_nopriv h hn hn10 hS H hp hnp
  have h5 := step2 h hn hn10 hS H Sh hnp
  by_cases h1 : ∃ c, c < n ∧ freq S q1 c = 1
  · exact step1 h hn hn10 hS Sh hnp h1 h5
  · exact step3 h hn hn10 hS H Sh (fun c hc e => h1 ⟨c, hc, e⟩) h5

theorem OddSet.take {n l : Nat} {S : List Str} (h : OddSet n l S) (k : Nat) : OddSet n l (S.take k) :=
  ⟨fun u hu => h.1 u (List.mem_of_mem_take hu), h.2.sublist (List.take_sublist k S)⟩

/-- **Theorem 6**, from Lemma 10: `f(6, n) = 6 (n - 2) - 1` for `n ≡ 2 (mod 4)`, `n ≥ 10`. -/
theorem theorem6_of_L10 {n : Nat} (hn : n % 4 = 2) (hn10 : 10 ≤ n)
    (H : ∀ S, OddSet n 6 S → S.length = 6 * (n - 2) → L10 n S) :
    Largest n 6 (6 * (n - 2) - 1) := by
  refine ⟨lower_two n 6 (by omega) (by decide) (by omega), fun S h => ?_⟩
  apply Nat.le_of_not_lt
  intro hlt
  have hk : (S.take (6 * (n - 2))).length = 6 * (n - 2) := by
    rw [List.length_take]; omega
  exact no_six (h.take _) hn hn10 hk (H _ (h.take _) hk)

end XorPower

#print axioms XorPower.theorem6_of_L10
