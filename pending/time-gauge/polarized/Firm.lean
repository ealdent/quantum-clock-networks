import Words
import Reversed
import Large

/- **States with a definite geometry.** Take a family of states that is labelled by a scale. Suppose every single operator that takes waves away acts as a number, up to a rest that gets small at large scales, and that all words of such operators stay bounded. Then every product of any number of metric entries, at different instants, has the value that one gets from the numbers. Nothing else about the states is used. -/
namespace Firm
open Swaps Mirror Weave Entries Relations Conjugate Shift Glide Evolve Faithful Metric Crest Gathered Crossed Words Reversed
open Filter Topology Asymptotics
open scoped ComplexConjugate InnerProductSpace

/-- An operator whose point depends on the scale. -/
abbrev Moving := (Bool × Bool) × (ℝ → Right)

/-- The word at one scale. -/
def now (ℓ : List Moving) (c : ℝ) : List Letter := ℓ.map fun x => (x.1, x.2 c)

/-- The point keeps away from the edge. -/
def Fair (y : ℝ → Right) : Prop := ∃ δ : ℝ, 0 < δ ∧ ∀ c, 1 / 2 + δ ≤ (y c).1.re

/-- A notion of size for families of vectors. -/
structure Kind (P : (ℝ → Waves) → Prop) : Prop where
  add : ∀ {f g : ℝ → Waves}, P f → P g → P fun c => f c + g c
  smul : ∀ {k : ℝ → ℂ} {K : ℝ}, (∀ c, ‖k c‖ ≤ K) → ∀ {f : ℝ → Waves}, P f → P fun c => k c • f c
  dom : ∀ {f g h : ℝ → Waves} (K : ℝ), P f → P g → (∀ c, ‖h c‖ ≤ K * (‖f c‖ + ‖g c‖)) → P h

variable {e : ℝ → ℝ}

theorem kind_big (e : ℝ → ℝ) : Kind fun f => f =O[atTop] e where
  add h h' := h.add h'
  smul {k K} hk {f} h := (IsBigO.of_bound K (Eventually.of_forall fun c => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hk c) (norm_nonneg _))).trans h
  dom {f g h'} K h1 h2 hK := (IsBigO.of_bound K (Eventually.of_forall fun c => by rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]; exact hK c)).trans (h1.norm_left.add h2.norm_left)

theorem kind_small (e : ℝ → ℝ) : Kind fun f => f =o[atTop] e where
  add h h' := h.add h'
  smul {k K} hk {f} h := (IsBigO.of_bound K (Eventually.of_forall fun c => by rw [norm_smul]; exact mul_le_mul_of_nonneg_right (hk c) (norm_nonneg _))).trans_isLittleO h
  dom {f g h'} K h1 h2 hK := (IsBigO.of_bound K (Eventually.of_forall fun c => by rw [Real.norm_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]; exact hK c)).trans_isLittleO (h1.norm_left.add h2.norm_left)

/-- All words on this family are of the kind `P`. -/
def All (P : (ℝ → Waves) → Prop) (q : ℝ → Waves) : Prop := ∀ ℓ : List Moving, (∀ x ∈ ℓ, Fair x.2) → P fun c => takes (now ℓ c) (q c)

/-- All words stay bounded, in units of `e`. -/
abbrev Tame (e : ℝ → ℝ) : (ℝ → Waves) → Prop := All fun f => f =O[atTop] e

/-- All words get small, in units of `e`. -/
abbrev Tiny (e : ℝ → ℝ) : (ℝ → Waves) → Prop := All fun f => f =o[atTop] e

theorem now_append (ℓ ℓ' : List Moving) (c : ℝ) : now (ℓ ++ ℓ') c = now ℓ c ++ now ℓ' c := List.map_append ..

section kind
variable {P : (ℝ → Waves) → Prop} (hP : Kind P) {p q : ℝ → Waves}
include hP

theorem All.add (h : All P p) (h' : All P q) : All P fun c => p c + q c := fun ℓ hℓ => by
  simp only [takes_add]
  exact hP.add (h ℓ hℓ) (h' ℓ hℓ)

theorem All.smul {k : ℝ → ℂ} {K : ℝ} (hk : ∀ c, ‖k c‖ ≤ K) (h : All P q) : All P fun c => k c • q c := fun ℓ hℓ => by
  simp only [takes_smul]
  exact hP.smul hk (h ℓ hℓ)

theorem All.sub (h : All P p) (h' : All P q) : All P fun c => p c - q c := by
  have := h.add hP (h'.smul hP (k := fun _ => -1) (K := 1) fun _ => by simp)
  simpa only [neg_one_smul, ← sub_eq_add_neg] using this

omit hP in
theorem All.remove (h : All P q) (a b : Bool) {y : ℝ → Right} (hy : Fair y) : All P fun c => remove a b (y c) (q c) := fun ℓ hℓ => by
  have := h (ℓ ++ [((a, b), y)]) fun x hx => by
    rcases List.mem_append.mp hx with h | h
    · exact hℓ x h
    · rw [List.mem_singleton.mp h]; exact hy
  simp only [now_append, takes_append] at this
  exact this

theorem All.slide (h : All P q) (k : Ahead) : All P fun c => slide k (q c) := fun ℓ hℓ => by
  have := h (ℓ.map fun x => (x.1, fun c => shifted k (x.2 c))) fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨δ, d0, hd⟩ := hℓ y hy
    refine ⟨δ, d0, fun c => ?_⟩
    show _ ≤ ((y.2 c).1 + k.1).re
    rw [Complex.add_re]
    linarith [hd c, k.2]
  refine hP.dom 1 this this fun c => ?_
  rw [takes_slide]
  refine (Cluster.slide_short _ _).trans ?_
  have e1 : (now ℓ c).map (fun x => (x.1, shifted k x.2)) = now (ℓ.map fun x => (x.1, fun c => shifted k (x.2 c))) c := by simp [now]
  rw [e1]
  linarith [norm_nonneg (takes (now (ℓ.map fun x => (x.1, fun c => shifted k (x.2 c))) c) (q c))]

end kind

/-- The exchange rule with the numbers written out. -/
theorem swap (a b c d : Bool) (y z : Right) (q : Waves) : remove a b y (create c d z q) = (((y.1 + z.1) ^ 2 - 1)⁻¹ * ((y.1 + z.1) * (y.1 + z.1 - 1))) • create c d z (remove a b y q) + ((((y.1 + z.1) ^ 2 - 1)⁻¹ * (y.1 + z.1)) • create a d z (remove c b y q)
    + ((((y.1 + z.1) ^ 2 - 1)⁻¹ * (y.1 + z.1 - 1) * if b = d then 1 else 0) • create c false z (remove a false y q) + ((((y.1 + z.1) ^ 2 - 1)⁻¹ * if b = d then 1 else 0) • create a false z (remove c false y q)
    + ((((y.1 + z.1) ^ 2 - 1)⁻¹ * (y.1 + z.1 - 1) * if b = d then 1 else 0) • create c true z (remove a true y q) + (((y.1 + z.1) ^ 2 - 1)⁻¹ * if b = d then 1 else 0) • create a true z (remove c true y q))))) := by
  have h : remove a b y (create c d z q) = ((y.1 + z.1) ^ 2 - 1)⁻¹ • (((y.1 + z.1) * (y.1 + z.1 - 1)) • create c d z (remove a b y q) + (y.1 + z.1) • create a d z (remove c b y q)
    + if b = d then ∑ m, ((y.1 + z.1 - 1) • create c m z (remove a m y q) + create a m z (remove c m y q)) else 0) := exchange a b c d y z q
  rw [h]
  split_ifs
  · rw [Fintype.sum_bool]
    module
  · module

/-- The numbers in the exchange rule are bounded. -/
theorem swap_bounded {δ : ℝ} (d0 : 0 < δ) {s : ℂ} (h : 1 + δ ≤ s.re) : ‖(s ^ 2 - 1)⁻¹‖ ≤ δ⁻¹ * δ⁻¹ ∧ ‖(s ^ 2 - 1)⁻¹ * s‖ ≤ δ⁻¹ ∧ ‖(s ^ 2 - 1)⁻¹ * (s - 1)‖ ≤ δ⁻¹ ∧ ‖(s ^ 2 - 1)⁻¹ * (s * (s - 1))‖ ≤ 1 + δ⁻¹ := by
  refine (Upright.factor d0 (s := s) ?_ ?_).2
  · refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.sub_re, Complex.one_re]; linarith
  · refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.one_re]; linarith

theorem Fair.sum {y z : ℝ → Right} (hy : Fair y) (hz : Fair z) : ∃ δ : ℝ, 0 < δ ∧ ∀ c, 1 + δ ≤ ((y c).1 + (z c).1).re := by
  obtain ⟨δ, d0, h⟩ := hy
  obtain ⟨δ', d0', h'⟩ := hz
  exact ⟨δ + δ', by linarith, fun c => by rw [Complex.add_re]; linarith [h c, h' c]⟩

theorem Fair.bar {y : ℝ → Right} (hy : Fair y) : Fair fun c => (y c).bar := by
  obtain ⟨δ, d0, h⟩ := hy
  exact ⟨δ, d0, fun c => by show _ ≤ (conj (y c).1).re; rw [Complex.conj_re]; exact h c⟩

/-- The length with one more wave. -/
theorem made_norm {δ : ℝ} (d0 : 0 < δ) (a b : Bool) {z : Right} (h : 1 / 2 + δ ≤ z.1.re) (q : Waves) : ‖create a b z q‖ ≤ (1 + δ⁻¹) * (‖remove a b z.bar q‖ + ‖remove a (!b) z.bar q‖) := by
  have i0 : 0 < δ⁻¹ := inv_pos.mpr d0
  have σ1 : 0 < 2 * z.1.re - 1 := by linarith
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [make_sq]
  have h1 : 2 * z.1.re / (2 * z.1.re - 1) ≤ 1 + δ⁻¹ := by
    have : 2 * z.1.re / (2 * z.1.re - 1) = 1 + (2 * z.1.re - 1)⁻¹ := by field_simp; ring
    rw [this]
    exact add_le_add_left (inv_anti₀ d0 (by linarith)) _
  have h2 : 2 * z.1.re / ((2 * z.1.re) ^ 2 - 1) ≤ 1 + δ⁻¹ := (div_le_div_of_nonneg_left (by linarith) σ1 (by nlinarith)).trans h1
  have x := norm_nonneg (remove a b z.bar q)
  have y := norm_nonneg (remove a (!b) z.bar q)
  have big : 1 + δ⁻¹ ≤ (1 + δ⁻¹) ^ 2 := by nlinarith
  calc _ ≤ (1 + δ⁻¹) * ‖remove a b z.bar q‖ ^ 2 + (1 + δ⁻¹) * ‖remove a (!b) z.bar q‖ ^ 2 := add_le_add (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
    _ ≤ (1 + δ⁻¹) ^ 2 * (‖remove a b z.bar q‖ ^ 2 + ‖remove a (!b) z.bar q‖ ^ 2) := by rw [← mul_add]; exact mul_le_mul_of_nonneg_right big (by positivity)
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- **One more wave** does not change the kind. -/
theorem All.create {P : (ℝ → Waves) → Prop} (hP : Kind P) {z : ℝ → Right} (hz : Fair z) {q : ℝ → Waves} (h : All P q) (a b : Bool) : All P fun c => create a b (z c) (q c) := fun ℓ => by
  induction ℓ using List.reverseRecOn generalizing q a b with
  | nil =>
    intro _
    obtain ⟨δ, d0, hd⟩ := hz
    exact hP.dom (1 + δ⁻¹) (h.remove a b (Fair.bar ⟨δ, d0, hd⟩) [] (by simp)) (h.remove a (!b) (Fair.bar ⟨δ, d0, hd⟩) [] (by simp)) fun c => made_norm d0 a b (hd c) (q c)
  | append_singleton ℓ x ih =>
    intro hℓ
    have hx : Fair x.2 := hℓ x (by simp)
    have hℓ' : ∀ x ∈ ℓ, Fair x.2 := fun y hy => hℓ y (by simp [hy])
    obtain ⟨δ, d0, hd⟩ := hx.sum hz
    have bd := fun c => swap_bounded d0 (hd c)
    have one : ∀ (t : Bool), ‖(if t then 1 else 0 : ℂ)‖ ≤ 1 := fun t => by cases t <;> simp
    have go : ∀ a' b' c' d', P fun c => takes (now ℓ c) (Glide.create a' b' (z c) (Glide.remove c' d' (x.2 c) (q c))) := fun a' b' c' d' => ih (h.remove c' d' hx) a' b' hℓ'
    simp only [now_append, takes_append]
    have e1 : ∀ c, takes (now [x] c) (Glide.create a b (z c) (q c)) = Glide.remove x.1.1 x.1.2 (x.2 c) (Glide.create a b (z c) (q c)) := fun c => rfl
    simp only [e1, swap, takes_add, takes_smul]
    have t3 : ∀ c, ‖(((x.2 c).1 + (z c).1) ^ 2 - 1)⁻¹ * ((x.2 c).1 + (z c).1 - 1) * (if x.1.2 = b then 1 else 0 : ℂ)‖ ≤ δ⁻¹ := fun c => by
      rw [norm_mul]
      split_ifs <;> simp only [norm_one, norm_zero, mul_one, mul_zero]
      · exact (bd c).2.2.1
      · positivity
    have t4 : ∀ c, ‖(((x.2 c).1 + (z c).1) ^ 2 - 1)⁻¹ * (if x.1.2 = b then 1 else 0 : ℂ)‖ ≤ δ⁻¹ * δ⁻¹ := fun c => by
      rw [norm_mul]
      split_ifs <;> simp only [norm_one, norm_zero, mul_one, mul_zero]
      · exact (bd c).1
      · positivity
    exact hP.add (hP.smul (fun c => (bd c).2.2.2) (go _ _ _ _)) (hP.add (hP.smul (fun c => (bd c).2.1) (go _ _ _ _)) (hP.add (hP.smul t3 (go _ _ _ _)) (hP.add (hP.smul t4 (go _ _ _ _)) (hP.add (hP.smul t3 (go _ _ _ _)) (hP.smul t4 (go _ _ _ _))))))

/-- Bounded times small is small. -/
theorem All.fade {q : ℝ → Waves} (h : Tame e q) {k : ℝ → ℂ} (hk : Tendsto k atTop (𝓝 0)) : Tiny e fun c => k c • q c := fun ℓ hℓ => by
  simp only [takes_smul]
  have := ((isLittleO_one_iff ℝ).mpr hk).norm_norm.mul_isBigO (h ℓ hℓ).norm_left
  simp only [norm_one, one_mul] at this
  exact IsLittleO.of_norm_left (this.congr_left fun c => (norm_smul _ _).symm)

/-- **A small vector whose words are bounded has small words.** This follows from the inequality of Cauchy and Schwarz: the length of `T₋ v` is the overlap of `v` with a longer word on `v`. -/
theorem still {q : ℝ → Waves} (h : Tame e q) (small : q =o[atTop] e) : Tiny e q := fun ℓ => by
  induction ℓ with
  | nil => exact fun _ => small
  | cons x ℓ ih =>
    intro hℓ
    have hx := hℓ x List.mem_cons_self
    have p := ih fun y hy => hℓ y (List.mem_cons_of_mem _ hy)
    have g : (fun c => create x.1.1 x.1.2 (x.2 c).bar (takes (now (x :: ℓ) c) (q c))) =O[atTop] e := by
      have t : Tame e fun c => takes (now (x :: ℓ) c) (q c) := fun ℓ' hℓ' => by
        have := h (ℓ' ++ (x :: ℓ)) fun y hy => (List.mem_append.mp hy).elim (hℓ' y) (hℓ y)
        simp only [now_append, takes_append] at this
        exact this
      exact All.create (kind_big e) hx.bar t x.1.1 x.1.2 [] (by simp)
    have sq : (fun c => ‖takes (now (x :: ℓ) c) (q c)‖ ^ 2) =o[atTop] fun c => e c ^ 2 := by
      have m := p.norm_left.mul_isBigO g.norm_left
      simp only [← pow_two] at m
      refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun c => ?_)) m
      rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      have s : ((‖takes (now (x :: ℓ) c) (q c)‖ ^ 2 : ℝ) : ℂ) = ⟪takes (now ℓ c) (q c), create x.1.1 x.1.2 (x.2 c).bar (takes (now (x :: ℓ) c) (q c))⟫_ℂ := by
        rw [← adjoint' x.1.1 x.1.2 (x.2 c)]
        show _ = ⟪takes (now (x :: ℓ) c) (q c), takes (now (x :: ℓ) c) (q c)⟫_ℂ
        rw [inner_self_eq_norm_sq_to_K]
        push_cast
        rfl
      have := norm_inner_le_norm (𝕜 := ℂ) (takes (now ℓ c) (q c)) (create x.1.1 x.1.2 (x.2 c).bar (takes (now (x :: ℓ) c) (q c)))
      rw [← s, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
      exact this
    exact IsLittleO.of_norm_left (sq.of_pow two_ne_zero)

/-- **An operator passes one more wave**, if the wave is far from its point. -/
theorem pass {q : ℝ → Waves} (h : Tame e q) {y z : ℝ → Right} (hy : Fair y) (hz : Fair z) (far : Tendsto (fun c => ‖(y c).1 + (z c).1‖) atTop atTop) {a b : Bool} {m : ℂ} (rest : Tiny e fun c => remove a b (y c) (q c) - m • q c) (c' d : Bool) :
    Tiny e fun c => remove a b (y c) (create c' d (z c) (q c)) - m • create c' d (z c) (q c) := by
  let s : ℝ → ℂ := fun c => (y c).1 + (z c).1
  obtain ⟨δ, d0, hd⟩ := hy.sum hz
  have n1 : ∀ c, s c - 1 ≠ 0 := fun c h => by
    have := congrArg Complex.re h
    rw [Complex.sub_re, Complex.one_re, Complex.zero_re] at this
    linarith [hd c]
  have n2 : ∀ c, s c + 1 ≠ 0 := fun c h => by
    have := congrArg Complex.re h
    rw [Complex.add_re, Complex.one_re, Complex.zero_re] at this
    linarith [hd c]
  have n3 : ∀ c, s c ^ 2 - 1 ≠ 0 := fun c => by
    rw [show s c ^ 2 - 1 = (s c - 1) * (s c + 1) by ring]
    exact mul_ne_zero (n1 c) (n2 c)
  have inv : ∀ w : ℂ, Tendsto (fun c => (s c + w)⁻¹) atTop (𝓝 0) := fun w => by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_inv]
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun c => ?_) (tendsto_atTop_add_const_right atTop (-‖w‖) far))
    have := norm_sub_norm_le (s c) (-w)
    rw [norm_neg, sub_neg_eq_add] at this
    exact this
  have k1 : Tendsto (fun c => (s c ^ 2 - 1)⁻¹ * (s c * (s c - 1)) - 1) atTop (𝓝 0) := by
    have := (inv 1).neg
    rw [neg_zero] at this
    refine this.congr fun c => ?_
    have := n1 c
    have := n2 c
    have := n3 c
    field_simp
    ring
  have k2 : Tendsto (fun c => (s c ^ 2 - 1)⁻¹ * s c) atTop (𝓝 0) := by
    have := ((inv 1).add (inv (-1))).const_mul (1 / 2)
    rw [add_zero, mul_zero] at this
    refine this.congr fun c => ?_
    have := n1 c
    have := n2 c
    have := n3 c
    rw [← sub_eq_add_neg]
    field_simp
    ring
  have k3 : ∀ t : ℂ, Tendsto (fun c => (s c ^ 2 - 1)⁻¹ * (s c - 1) * t) atTop (𝓝 0) := fun t => by
    have := (inv 1).mul_const t
    rw [zero_mul] at this
    refine this.congr fun c => ?_
    have := n1 c
    have := n2 c
    have := n3 c
    field_simp
    ring
  have k4 : ∀ t : ℂ, Tendsto (fun c => (s c ^ 2 - 1)⁻¹ * t) atTop (𝓝 0) := fun t => by
    have := ((inv 1).mul (inv (-1))).mul_const t
    rw [zero_mul, zero_mul] at this
    refine this.congr fun c => ?_
    have := n1 c
    have := n2 c
    have := n3 c
    rw [← sub_eq_add_neg]
    field_simp
    ring
  have go : ∀ a' b' c' d', Tame e fun c => create a' b' (z c) (remove c' d' (y c) (q c)) := fun a' b' c' d' => (h.remove c' d' hy).create (kind_big e) hz a' b'
  have K := kind_small e
  have t := (rest.create K hz c' d).add K (((go c' d a b).fade k1).add K (((go a d c' b).fade k2).add K (((go c' false a false).fade (k3 (if b = d then 1 else 0))).add K (((go a false c' false).fade (k4 (if b = d then 1 else 0))).add K
    (((go c' true a true).fade (k3 (if b = d then 1 else 0))).add K ((go a true c' true).fade (k4 (if b = d then 1 else 0))))))))
  intro ℓ hℓ
  refine (t ℓ hℓ).congr_left fun c => congrArg _ ?_
  beta_reduce
  rw [swap, map_sub, map_smul]
  module

/-- The point at the instant `t`, at the distance `ρ` from the edge. -/
def post {ρ : ℝ} (h : 1 / 2 < ρ) (t : ℝ) : Right := ⟨t * Complex.I + ρ, by simpa using h⟩

theorem post_fair {ρ : ℝ} (h : 1 / 2 < ρ) (t : ℝ → ℝ) : Fair fun c => post h (t c) := ⟨ρ - 1 / 2, by linarith, fun c => by simp [post]⟩

theorem post_bar {ρ : ℝ} (h : 1 / 2 < ρ) (t : ℝ) : (post h t).bar = post h (-t) := Subtype.ext (by
  show conj ((t : ℂ) * Complex.I + ρ) = ((-t : ℝ) : ℂ) * Complex.I + ρ
  rw [map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring)

/-- The unit of length for vectors at the scale `c`. -/
noncomputable def size (S : ℝ → ℝ → Waves) (c : ℝ) : ℝ := ‖S c 0‖

/-- **States with a definite geometry at large scales.** The state `S c κ` belongs to the scale `c` and the damping `κ`. More damping leads from one to the other. All words stay bounded. A single operator at the instant `c τ` gives the number `μ a b τ`, up to a rest that gets small compared with the state. No damping makes the state much smaller. -/
structure Solid (S : ℝ → ℝ → Waves) (μ : Bool → Bool → ℝ → ℂ) : Prop where
  slid : ∀ (κ : ℝ) {k : ℝ} (hk : 0 ≤ k), ∀ᶠ c in atTop, slide (ahead k hk) (S c κ) = S c (κ + k)
  tame : ∀ κ, Tame (size S) fun c => S c κ
  sees : ∀ (κ : ℝ) (a b : Bool) {ρ : ℝ} (h : 1 / 2 < ρ) (τ : ℝ), (fun c => remove a b (post h (c * τ)) (S c κ) - μ a b τ • S c κ) =o[atTop] size S
  lasts : ∀ κ : ℝ, size S =O[atTop] fun c => S c κ
  there : ∀ᶠ c in atTop, 0 < size S c

variable {S : ℝ → ℝ → Waves} {μ : Bool → Bool → ℝ → ℂ}

/-- A wave that is made at the instant `c θ`. -/
abbrev Spot := (Bool × Bool) × {ρ : ℝ // 1 / 2 < ρ} × ℝ

/-- Several waves are made. -/
noncomputable def makes (W : List Spot) (c : ℝ) (q : Waves) : Waves := W.foldr (fun w p => create w.1.1 w.1.2 (post w.2.1.2 (c * w.2.2)) p) q

theorem makes_cons (w : Spot) (W : List Spot) (c : ℝ) (q : Waves) : makes (w :: W) c q = create w.1.1 w.1.2 (post w.2.1.2 (c * w.2.2)) (makes W c q) := rfl

theorem makes_tame {q : ℝ → Waves} (h : Tame e q) (W : List Spot) : Tame e fun c => makes W c (q c) := by
  induction W with
  | nil => exact h
  | cons w W ih => exact ih.create (kind_big e) (post_fair _ _) _ _

/-- The operators that take waves away see the same numbers after other waves have been made at other instants. -/
theorem Solid.through (H : Solid S μ) (κ : ℝ) (a b : Bool) {ρ : ℝ} (h : 1 / 2 < ρ) (τ : ℝ) (W : List Spot) (far : ∀ w ∈ W, τ + w.2.2 ≠ 0) :
    Tiny (size S) fun c => remove a b (post h (c * τ)) (makes W c (S c κ)) - μ a b τ • makes W c (S c κ) := by
  induction W with
  | nil =>
    refine still ?_ (H.sees κ a b h τ)
    exact ((H.tame κ).remove a b (post_fair h _)).sub (kind_big _) ((H.tame κ).smul (kind_big _) (k := fun _ => μ a b τ) fun _ => le_rfl)
  | cons w W ih =>
    refine pass (makes_tame (H.tame κ) W) (post_fair h _) (post_fair _ _) ?_ (ih fun v hv => far v (List.mem_cons_of_mem _ hv)) _ _
    refine (Large.grows (((ρ + w.2.1.1 : ℝ) : ℂ)) (far w List.mem_cons_self)).congr fun c => congrArg norm ?_
    show _ = ((c * τ : ℝ) : ℂ) * Complex.I + ρ + (((c * w.2.2 : ℝ) : ℂ) * Complex.I + w.2.1.1)
    push_cast
    ring

theorem inner_small {f g : ℝ → Waves} (hf : f =o[atTop] e) (hg : g =O[atTop] e) : (fun c => ⟪f c, g c⟫_ℂ) =o[atTop] fun c => e c ^ 2 := by
  have m := hf.norm_left.mul_isBigO hg.norm_left
  simp only [← pow_two] at m
  refine IsBigO.trans_isLittleO (IsBigO.of_bound 1 (Eventually.of_forall fun c => ?_)) m
  rw [one_mul, Real.norm_of_nonneg (by positivity)]
  exact norm_inner_le_norm _ _

theorem inner_small' {f g : ℝ → Waves} (hf : f =O[atTop] e) (hg : g =o[atTop] e) : (fun c => ⟪f c, g c⟫_ℂ) =o[atTop] fun c => e c ^ 2 := by
  refine IsLittleO.of_norm_left ((inner_small hg hf).norm_left.congr_left fun c => ?_)
  rw [← inner_conj_symm, RCLike.norm_conj]

/-- **The geometry**: what one gets for the metric from the numbers. -/
noncomputable def shaped (μ : Bool → Bool → ℝ → ℂ) (a b : Bool) (τ : ℝ) : ℂ := ∑ d, conj (μ a d τ) * μ b d τ

variable {r : ℝ}

/-- Products of the metric at the instants `c τ`, each between two dampings. The last in the list acts first. -/
noncomputable def meters (hr : 1 / 2 < r) (c : ℝ) (l : List ((Bool × Bool) × ℝ)) (u : Waves) : Waves := l.foldr (fun x v => between hr (c * x.2) x.1.1 x.1.2 v) u

theorem between_eq (hr : 1 / 2 < r) (t : ℝ) (a b : Bool) (u : Waves) : between hr t a b u = ∑ d, create a d (post hr (-t)) (slide (ahead r (by linarith)) (slide (ahead r (by linarith)) (remove b d (post hr t) u))) := by
  have h : 1 / 2 < (ahead r (by linarith)).1.re := by show 1 / 2 < (r : ℂ).re; rwa [Complex.ofReal_re]
  rw [between]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [feel_eq b d t _ h rfl]
  have e1 : mid hr t = post hr (-t) := Subtype.ext (by
    show (r : ℂ) - t * Complex.I = ((-t : ℝ) : ℂ) * Complex.I + r
    push_cast
    ring)
  rw [e1]
  rfl

theorem between_tame {q : ℝ → Waves} (h : Tame e q) (hr : 1 / 2 < r) (t : ℝ → ℝ) (a b : Bool) : Tame e fun c => between hr (t c) a b (q c) := by
  have K := kind_big e
  simp only [between_eq, Fintype.sum_bool]
  have go := fun d => (((h.remove b d (post_fair hr t)).slide K (ahead r (by linarith))).slide K (ahead r (by linarith))).create K (post_fair hr fun c => -t c) a d
  exact (go true).add K (go false)

theorem meters_tame {q : ℝ → Waves} (h : Tame e q) (hr : 1 / 2 < r) (l : List ((Bool × Bool) × ℝ)) : Tame e fun c => meters hr c l (q c) := by
  induction l with
  | nil => exact h
  | cons x l ih => exact between_tame ih hr _ _ _

theorem makes_slide (k : Ahead) (W : List Spot) (c : ℝ) (q : Waves) (hk : k.1.im = 0) : slide k (makes W c q) = makes (W.map fun w => (w.1, ⟨w.2.1.1 + k.1.re, by linarith [w.2.1.2, k.2]⟩, w.2.2)) c (slide k q) := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    rw [makes_cons, List.map_cons, makes_cons, ← ih]
    refine (move_entry _ _ _ _ _).trans ?_
    refine congrArg (fun z => create _ _ z _) (Subtype.ext ?_)
    show ((c * w.2.2 : ℝ) : ℂ) * Complex.I + w.2.1.1 + k.1 = ((c * w.2.2 : ℝ) : ℂ) * Complex.I + ((w.2.1.1 + k.1.re : ℝ) : ℂ)
    have : k.1 = (k.1.re : ℂ) := Complex.ext (by simp) (by simpa using hk)
    rw [Complex.ofReal_add, ← this]
    ring

/-- **Every product of the metric has the value from the numbers.** The waves in `W` are needed for the proof by induction. -/
theorem Solid.meets (H : Solid S μ) (hr : 1 / 2 < r) (l : List ((Bool × Bool) × ℝ)) (nd : (l.map Prod.snd).Nodup) : ∀ (W : List Spot), (∀ w ∈ W, ∀ x ∈ l, x.2 + w.2.2 ≠ 0) → ∀ κ κ' : ℝ,
    (fun c => ⟪makes W c (S c κ'), meters hr c l (S c κ)⟫_ℂ - (W.map fun w => μ w.1.1 w.1.2 (-w.2.2)).prod * (l.map fun x => shaped μ x.1.1 x.1.2 x.2).prod * ⟪S c (κ' + 2 * r * l.length), S c κ⟫_ℂ) =o[atTop] fun c => size S c ^ 2 := by
  induction l with
  | nil =>
    intro W _ κ κ'
    have z : ∀ (c : ℝ) (u : Waves), meters hr c [] u = u := fun _ _ => rfl
    simp only [z, List.map_nil, List.prod_nil, mul_one, List.length_nil, Nat.cast_zero, mul_zero, add_zero]
    induction W with
    | nil =>
      simp only [List.map_nil, List.prod_nil, one_mul]
      refine (isLittleO_zero _ _).congr_left fun c => ?_
      exact (sub_self _).symm
    | cons w W ih =>
      have a1 := inner_small' (makes_tame (H.tame κ') W [] (by simp)) (H.sees κ w.1.1 w.1.2 w.2.1.2 (-w.2.2))
      refine (a1.add ((ih (by simp)).const_mul_left (μ w.1.1 w.1.2 (-w.2.2)))).congr_left fun c => ?_
      have ad : ⟪makes (w :: W) c (S c κ'), S c κ⟫_ℂ = ⟪makes W c (S c κ'), remove w.1.1 w.1.2 (post w.2.1.2 (c * -w.2.2)) (S c κ)⟫_ℂ := by
        rw [makes_cons, adjoint, post_bar, mul_neg]
      show ⟪makes W c (S c κ'), remove w.1.1 w.1.2 (post w.2.1.2 (c * -w.2.2)) (S c κ) - μ w.1.1 w.1.2 (-w.2.2) • S c κ⟫_ℂ + _ = ⟪makes (w :: W) c (S c κ'), S c κ⟫_ℂ - _
      rw [ad, inner_sub_right, inner_smul_right, List.map_cons, List.prod_cons]
      ring
  | cons x l ih =>
    intro W far κ κ'
    have r0 : 0 ≤ r := by linarith
    rw [List.map_cons, List.nodup_cons] at nd
    let R := ahead r r0
    let up : Spot → Spot := fun w => (w.1, ⟨w.2.1.1 + r + r, by linarith [w.2.1.2]⟩, w.2.2)
    let v : ℝ → Waves := fun c => meters hr c l (S c κ)
    have tv : Tame (size S) v := meters_tame (H.tame κ) hr l
    have big : ∀ d, (fun c => slide R (slide R (remove x.1.2 d (post hr (c * x.2)) (v c)))) =O[atTop] size S := fun d => ((tv.remove _ _ (post_fair hr _)).slide (kind_big _) R).slide (kind_big _) R [] (by simp)
    have one : ∀ d, (fun c => ⟪remove x.1.1 d (post hr (c * x.2)) (makes W c (S c κ')) - μ x.1.1 d x.2 • makes W c (S c κ'), slide R (slide R (remove x.1.2 d (post hr (c * x.2)) (v c)))⟫_ℂ) =o[atTop] fun c => size S c ^ 2 := fun d =>
      inner_small (H.through κ' x.1.1 d hr x.2 W (fun w hw => far w hw x List.mem_cons_self) [] (by simp)) (big d)
    have two : ∀ d, (fun c => ⟪makes W c (S c κ'), slide R (slide R (remove x.1.2 d (post hr (c * x.2)) (v c)))⟫_ℂ - μ x.1.2 d x.2 * ((W.map fun w => μ w.1.1 w.1.2 (-w.2.2)).prod * (l.map fun x => shaped μ x.1.1 x.1.2 x.2).prod * ⟪S c (κ' + 2 * r * (l.length + 1)), S c κ⟫_ℂ)) =o[atTop] fun c => size S c ^ 2 := fun d => by
      have i := ih nd.2 (((x.1.2, d), ⟨r, hr⟩, -x.2) :: W.map up) (fun w hw y hy => ?_) κ (κ' + r + r)
      · refine i.congr' ?_ (EventuallyEq.refl _ _)
        filter_upwards [H.slid κ' r0, H.slid (κ' + r) r0] with c h1 h2
        have b1 : R.bar = R := ahead_bar _
        have m : ⟪makes W c (S c κ'), slide R (slide R (remove x.1.2 d (post hr (c * x.2)) (v c)))⟫_ℂ = ⟪makes (((x.1.2, d), ⟨r, hr⟩, -x.2) :: W.map up) c (S c (κ' + r + r)), v c⟫_ℂ := by
          have s1 : ∀ p q : Waves, ⟪p, slide R q⟫_ℂ = ⟪slide R p, q⟫_ℂ := fun p q => by rw [slide_inner, b1]
          have im : R.1.im = 0 := Complex.ofReal_im r
          rw [s1, s1, makes_slide R W c _ im, makes_slide R _ c _ im, h1, h2, makes_cons, List.map_map]
          rw [adjoint, post_bar, mul_neg, neg_neg]
          rfl
        have p1 : ((W.map up).map fun w : Spot => μ w.1.1 w.1.2 (-w.2.2)) = W.map fun w => μ w.1.1 w.1.2 (-w.2.2) := by rw [List.map_map]; rfl
        rw [m, List.map_cons, List.prod_cons, p1]
        simp only [neg_neg]
        rw [show κ' + r + r + 2 * r * (l.length : ℝ) = κ' + 2 * r * (l.length + 1) by ring]
        ring
      · rcases List.mem_cons.mp hw with rfl | hw
        · show y.2 + -x.2 ≠ 0
          rw [← sub_eq_add_neg]
          exact sub_ne_zero.mpr fun h => nd.1 (by rw [← h]; exact List.mem_map_of_mem hy)
        · obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
          exact far w' hw' y (List.mem_cons_of_mem _ hy)
    have all := ((one true).add ((two true).const_mul_left (conj (μ x.1.1 true x.2)))).add ((one false).add ((two false).const_mul_left (conj (μ x.1.1 false x.2))))
    refine all.congr_left fun c => ?_
    have un : ⟪makes W c (S c κ'), meters hr c (x :: l) (S c κ)⟫_ℂ = ∑ d, ⟪remove x.1.1 d (post hr (c * x.2)) (makes W c (S c κ')), slide R (slide R (remove x.1.2 d (post hr (c * x.2)) (v c)))⟫_ℂ := by
      show ⟪_, between hr (c * x.2) x.1.1 x.1.2 (v c)⟫_ℂ = _
      rw [between_eq, inner_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [adjoint', post_bar]
    rw [un, Fintype.sum_bool, List.map_cons, List.prod_cons, shaped, Fintype.sum_bool, List.length_cons]
    simp only [inner_sub_left, inner_smul_left]
    push_cast
    ring

theorem Solid.alive (H : Solid S μ) (κ : ℝ) : ∀ᶠ c in atTop, 0 < ‖S c κ‖ := by
  obtain ⟨K, hK⟩ := (H.lasts κ).bound
  filter_upwards [hK, H.there] with c h1 h2
  refine lt_of_le_of_ne (norm_nonneg _) fun z => ?_
  rw [← z, mul_zero, Real.norm_of_nonneg h2.le] at h1
  linarith

/-- **The geometry is real.** This is so because the metric is a symmetric operator. -/
theorem Solid.shaped_real (H : Solid S μ) (hr : 1 / 2 < r) (a b : Bool) (τ : ℝ) : conj (shaped μ a b τ) = shaped μ a b τ := by
  have r0 : 0 ≤ r := by linarith
  have m := H.meets hr [((a, b), τ)] (by simp) [] (by simp) 0 0
  simp only [List.map_nil, List.prod_nil, List.map_cons, List.prod_cons, one_mul, mul_one, List.length_cons, List.length_nil] at m
  -- the overlap is the square of a length
  have N : ∀ᶠ c in atTop, ⟪S c (0 + 2 * r * ((0 + 1 : ℕ) : ℝ)), S c 0⟫_ℂ = ((‖S c r‖ ^ 2 : ℝ) : ℂ) := by
    filter_upwards [H.slid 0 r0, H.slid (0 + r) r0] with c h1 h2
    have b1 : (ahead r r0).bar = ahead r r0 := ahead_bar _
    rw [show 0 + 2 * r * ((0 + 1 : ℕ) : ℝ) = 0 + r + r by push_cast; ring, ← h2, slide_inner, b1, h1, zero_add, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  have big : (fun c => size S c ^ 2) =O[atTop] fun c => ((‖S c r‖ ^ 2 : ℝ) : ℂ) := by
    refine ((H.lasts r).norm_right.pow 2).trans (IsBigO.of_bound 1 (Eventually.of_forall fun c => ?_))
    rw [one_mul, Complex.norm_real]
  let g := shaped μ a b τ
  let F : ℝ → ℂ := fun c => ⟪S c 0, between hr (c * τ) a b (S c 0)⟫_ℂ
  have Fr : ∀ c, conj (F c) = F c := fun c => by simp only [F]; rw [inner_conj_symm, between_symm]
  have m1 : (fun c => F c - g * ((‖S c r‖ ^ 2 : ℝ) : ℂ)) =o[atTop] fun c => ((‖S c r‖ ^ 2 : ℝ) : ℂ) := by
    refine (m.congr' ?_ (EventuallyEq.refl _ _)).trans_isBigO big
    filter_upwards [N] with c hc
    rw [hc]
    rfl
  have m2 : (fun c => F c - conj g * ((‖S c r‖ ^ 2 : ℝ) : ℂ)) =o[atTop] fun c => ((‖S c r‖ ^ 2 : ℝ) : ℂ) := by
    refine IsLittleO.of_norm_left (m1.norm_left.congr_left fun c => ?_)
    rw [← RCLike.norm_conj, map_sub, map_mul, Fr, Complex.conj_ofReal]
  have d : (fun c => (conj g - g) * ((‖S c r‖ ^ 2 : ℝ) : ℂ)) =o[atTop] fun c => ((‖S c r‖ ^ 2 : ℝ) : ℂ) := (m1.sub m2).congr_left fun c => by ring
  by_contra ne
  have ne' : conj g - g ≠ 0 := sub_ne_zero.mpr ne
  have d' : (fun c => ((‖S c r‖ ^ 2 : ℝ) : ℂ)) =o[atTop] fun c => ((‖S c r‖ ^ 2 : ℝ) : ℂ) := (isLittleO_const_mul_left_iff ne').mp d
  refine isLittleO_irrefl (Eventually.frequently ?_) d'
  filter_upwards [H.alive r] with c hc
  exact_mod_cast (pow_pos hc 2).ne'

#print axioms kind_big
#print axioms kind_small
#print axioms now_append
#print axioms All.add
#print axioms All.smul
#print axioms All.sub
#print axioms All.remove
#print axioms All.slide
#print axioms swap
#print axioms swap_bounded
#print axioms Fair.sum
#print axioms Fair.bar
#print axioms made_norm
#print axioms All.create
#print axioms All.fade
#print axioms still
#print axioms pass
#print axioms post_fair
#print axioms post_bar
#print axioms makes_cons
#print axioms makes_tame
#print axioms Solid.through
#print axioms inner_small
#print axioms inner_small'
#print axioms between_eq
#print axioms between_tame
#print axioms meters_tame
#print axioms makes_slide
#print axioms Solid.meets
#print axioms Solid.alive
#print axioms Solid.shaped_real
end Firm
