import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension

/- When a form cannot be negative. A form on finitely many vectors is given by its values `K i j`. A flow changes the vectors: every one grows at a rate with a positive real part, and goes over into ones of lower rank besides. If the form grows along the flow, for every combination of the vectors, then it is nowhere negative. This is used to show that the states of a quantum theory have lengths. -/
namespace Outgrow
open scoped InnerProductSpace ComplexConjugate

variable {ι : Type*} [Fintype ι]

/-- The value of the form with entries `K` at two combinations. -/
noncomputable def form (K : ι → ι → ℂ) (x y : ι → ℂ) : ℂ := ∑ i, ∑ j, conj (x i) * K i j * y j

/-- The flow: rates `e` and passages `h`. -/
noncomputable def flow (e : ι → ℂ) (h : ι → ι → ℂ) (x : ι → ℂ) : ι → ℂ := fun i => e i * x i + ∑ j, h i j * x j

theorem form_add (K : ι → ι → ℂ) (x y z : ι → ℂ) : form K x (y + z) = form K x y + form K x z := by
  simp only [form, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem form_smul (K : ι → ι → ℂ) (x y : ι → ℂ) (t : ℂ) : form K x (t • y) = t * form K x y := by
  simp only [form, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem form_conj {K : ι → ι → ℂ} (herm : ∀ i j, conj (K i j) = K j i) (x y : ι → ℂ) : conj (form K x y) = form K y x := by
  simp only [form, map_sum, map_mul, Complex.conj_conj, herm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem form_line {K : ι → ι → ℂ} (herm : ∀ i j, conj (K i j) = K j i) (x v : ι → ℂ) (t : ℝ) : (form K (x + (t : ℂ) • v) (x + (t : ℂ) • v)).re = (form K x x).re + 2 * t * (form K x v).re + t ^ 2 * (form K v v).re := by
  have a : form K (x + (t : ℂ) • v) (x + (t : ℂ) • v) = form K (x + (t : ℂ) • v) x + t * form K (x + (t : ℂ) • v) v := by rw [form_add, form_smul]
  have b : form K (x + (t : ℂ) • v) x = conj (form K x x + t * form K x v) := by rw [← form_conj herm, form_add, form_smul]
  have c : form K (x + (t : ℂ) • v) v = conj (form K v x + t * form K v v) := by rw [← form_conj herm, form_add, form_smul]
  have d : (form K v x).re = (form K x v).re := by rw [← form_conj herm x v, Complex.conj_re]
  rw [a, b, c]
  simp only [Complex.add_re, Complex.conj_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.conj_im, d]
  ring

/-- If a form that is nowhere negative vanishes at a vector, it vanishes between it and all others. -/
theorem touches {K : ι → ι → ℂ} (herm : ∀ i j, conj (K i j) = K j i) (pos : ∀ x, 0 ≤ (form K x x).re) {x : ι → ℂ} (zero : (form K x x).re = 0) (v : ι → ℂ) : (form K x v).re = 0 := by
  have q : ∀ t : ℝ, 0 ≤ 2 * t * (form K x v).re + t ^ 2 * (form K v v).re := fun t => by
    have := pos (x + (t : ℂ) • v)
    rw [form_line herm, zero] at this
    linarith
  set a := (form K x v).re
  set b := (form K v v).re
  have hb : 0 ≤ b := pos v
  have h := q (-a / (b + 1))
  have e : 2 * (-a / (b + 1)) * a + (-a / (b + 1)) ^ 2 * b = -(a ^ 2 * (b + 2)) / (b + 1) ^ 2 := by field_simp; ring
  rw [e, le_div_iff₀ (by positivity)] at h
  have : a ^ 2 * (b + 2) ≤ 0 := by linarith
  have : a ^ 2 ≤ 0 := by nlinarith [sq_nonneg a]
  exact pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm this (sq_nonneg a))

/-- The case of a flow that moves every combination outward. -/
theorem outward {K : ι → ι → ℂ} (herm : ∀ i j, conj (K i j) = K j i) (L : (ι → ℂ) → ι → ℂ) (out : ∀ x, x ≠ 0 → 0 < (∑ i, conj (x i) * L x i).re)
    (grows : ∀ x, 0 ≤ (form K x (L x)).re) (x : ι → ℂ) : 0 ≤ (form K x x).re := by
  classical
  by_contra neg
  push_neg at neg
  let f : EuclideanSpace ℂ ι → ℝ := fun y => (form K y y).re
  have cf : Continuous f := by
    refine Complex.continuous_re.comp (continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_)
    exact ((Complex.continuous_conj.comp (by fun_prop)).mul continuous_const).mul (by fun_prop)
  have scale : ∀ (t : ℝ) (y : ι → ℂ), (form K ((t : ℂ) • y) ((t : ℂ) • y)).re = t ^ 2 * (form K y y).re := fun t y => by
    have := form_line herm 0 y t
    have z : ∀ v, form K 0 v = 0 := fun v => by simp [form]
    rw [zero_add, z, z] at this
    rw [this, Complex.zero_re]
    ring
  let X : EuclideanSpace ℂ ι := WithLp.toLp 2 x
  have X0 : X ≠ 0 := fun h => by
    have : x = 0 := funext fun i => congrFun (congrArg WithLp.ofLp h) i
    rw [this] at neg
    simp [form] at neg
  have ne : (Metric.sphere (0 : EuclideanSpace ℂ ι) 1).Nonempty := ⟨((‖X‖⁻¹ : ℝ) : ℂ) • X, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr X0)]⟩
  obtain ⟨y, hy, least⟩ := (isCompact_sphere (0 : EuclideanSpace ℂ ι) 1).exists_isMinOn ne cf.continuousOn
  rw [mem_sphere_zero_iff_norm] at hy
  have sq : ∀ v : EuclideanSpace ℂ ι, (∑ i, conj (v i) * v i).re = ‖v‖ ^ 2 := fun v => by
    rw [EuclideanSpace.norm_sq_eq, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  set μ := f y with hμ
  have below : ∀ v : EuclideanSpace ℂ ι, μ * ‖v‖ ^ 2 ≤ f v := fun v => by
    rcases eq_or_ne v 0 with rfl | v0
    · simp [f, form]
    · have n0 := norm_ne_zero_iff.mpr v0
      have := least (show ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ Metric.sphere (0 : EuclideanSpace ℂ ι) 1 by
        rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm, inv_mul_cancel₀ n0])
      have e : f (((‖v‖⁻¹ : ℝ) : ℂ) • v) = ‖v‖⁻¹ ^ 2 * f v := scale _ _
      have : μ ≤ ‖v‖⁻¹ ^ 2 * f v := e ▸ this
      calc μ * ‖v‖ ^ 2 ≤ ‖v‖⁻¹ ^ 2 * f v * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ = f v := by field_simp
  have μneg : μ < 0 := by
    have := below X
    by_contra h
    push_neg at h
    exact absurd (this.trans_lt neg) (not_lt.mpr (mul_nonneg h (sq_nonneg _)))
  let K' : ι → ι → ℂ := fun i j => K i j - if i = j then (μ : ℂ) else 0
  have split : ∀ u v : ι → ℂ, form K' u v = form K u v - μ * ∑ i, conj (u i) * v i := fun u v => by
    simp only [form, K', mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
  have herm' : ∀ i j, conj (K' i j) = K' j i := fun i j => by
    simp only [K', map_sub, herm, apply_ite conj, Complex.conj_ofReal, map_zero, eq_comm]
  have pos' : ∀ v, 0 ≤ (form K' v v).re := fun v => by
    have := below (WithLp.toLp 2 v)
    rw [split, Complex.sub_re, Complex.re_ofReal_mul]
    have h : (∑ i, conj (v i) * v i).re = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 := sq (WithLp.toLp 2 v)
    rw [h]
    exact sub_nonneg.mpr this
  have zero' : (form K' y y).re = 0 := by
    rw [split, Complex.sub_re, Complex.re_ofReal_mul, sq y, hy]
    simp [μ, f]
  have t := touches herm' pos' zero' (L y)
  rw [split, Complex.sub_re, Complex.re_ofReal_mul] at t
  have y0 : (y : ι → ℂ) ≠ 0 := fun h => by
    have : y = 0 := by ext i; exact congrFun h i
    rw [this, norm_zero] at hy
    exact zero_ne_one hy
  nlinarith [grows y, out y y0, mul_neg_of_neg_of_pos μneg (out y y0)]

/-- **A form that grows along a flow with positive rates is nowhere negative.** The flow may take a vector over into others, if these have a lower rank `m`. -/
theorem nowhere {K : ι → ι → ℂ} (herm : ∀ i j, conj (K i j) = K j i) {e : ι → ℂ} (rate : ∀ i, 0 < (e i).re) {h : ι → ι → ℂ} (m : ι → ℕ) (down : ∀ i j, h i j ≠ 0 → m i < m j)
    (grows : ∀ x, 0 ≤ (form K x (flow e h x)).re) (x : ι → ℂ) : 0 ≤ (form K x x).re := by
  classical
  rcases isEmpty_or_nonempty ι with emp | ne
  · simp [form]
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => (e i).re
  set δ := (e i₀).re
  have δ0 : 0 < δ := rate i₀
  set H := ∑ i, ∑ j, ‖h i j‖
  have H0 : 0 ≤ H := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  set l : ℝ := min 1 (δ / (2 * (H + 1)))
  have l0 : 0 < l := lt_min one_pos (by positivity)
  have l1 : l ≤ 1 := min_le_left _ _
  have lH : l * H < δ := by
    calc l * H ≤ δ / (2 * (H + 1)) * H := mul_le_mul_of_nonneg_right (min_le_right _ _) H0
      _ < δ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  let p : ι → ℂ := fun i => ((l ^ m i : ℝ) : ℂ)
  have p0 : ∀ i, p i ≠ 0 := fun i => Complex.ofReal_ne_zero.mpr (pow_pos l0 _).ne'
  have pc : ∀ i, conj (p i) = p i := fun i => Complex.conj_ofReal _
  let K' : ι → ι → ℂ := fun i j => p i * K i j * p j
  let L : (ι → ℂ) → ι → ℂ := fun y i => (p i)⁻¹ * flow e h (fun j => p j * y j) i
  have moved : ∀ u v : ι → ℂ, form K' u v = form K (fun i => p i * u i) fun i => p i * v i := fun u v => by
    simp only [form, K', map_mul, pc]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have key := outward (K := K') (fun i j => by simp only [K', map_mul, pc, herm]; ring) L (fun y y0 => ?_) (fun y => ?_) fun i => (p i)⁻¹ * x i
  · rw [moved] at key
    simpa only [mul_inv_cancel_left₀ (p0 _)] using key
  · have expand : ∑ i, conj (y i) * L y i = ∑ i, e i * (conj (y i) * y i) + ∑ i, ∑ j, conj (y i) * ((p i)⁻¹ * h i j * p j) * y j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [L, flow, mul_add, Finset.mul_sum]
      congr 1
      · field_simp [p0 i]
      · exact Finset.sum_congr rfl fun j _ => by ring
    set N := ∑ i, ‖y i‖ ^ 2
    have N0 : 0 < N := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp y0
      exact lt_of_lt_of_le (by have := norm_pos_iff.mpr hi; positivity) (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
    have first : δ * N ≤ (∑ i, e i * (conj (y i) * y i)).re := by
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Complex.normSq_eq_conj_mul_self, Complex.re_mul_ofReal, Complex.normSq_eq_norm_sq]
      exact mul_le_mul_of_nonneg_right (hi₀ i) (sq_nonneg _)
    have small : ∀ i j, ‖(p i)⁻¹ * h i j * p j‖ ≤ l * ‖h i j‖ := fun i j => by
      rcases eq_or_ne (h i j) 0 with z | nz
      · simp [z]
      have lt := down i j nz
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt lt
      have l1' : l ^ (k + 1) ≤ l := by
        rw [pow_succ]
        exact mul_le_of_le_one_left l0.le (pow_le_one₀ l0.le l1)
      have e1 : (l ^ m i)⁻¹ * l ^ m j = l ^ (k + 1) := by
        rw [hk, add_assoc, pow_add, inv_mul_cancel_left₀ (pow_pos l0 _).ne']
      have e2 : (p i)⁻¹ * h i j * p j = ((l ^ (k + 1) : ℝ) : ℂ) * h i j := by
        rw [← e1]
        simp only [p, Complex.ofReal_mul, Complex.ofReal_inv]
        ring
      rw [e2, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos l0 _).le]
      exact mul_le_mul_of_nonneg_right l1' (norm_nonneg _)
    have two : ∀ i j, ‖y i‖ * ‖y j‖ ≤ N := fun i j => by
      have a := Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      have b := Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)
      simp only at a b
      nlinarith [sq_nonneg (‖y i‖ - ‖y j‖)]
    have second : ‖∑ i, ∑ j, conj (y i) * ((p i)⁻¹ * h i j * p j) * y j‖ ≤ l * H * N := by
      refine (norm_sum_le _ _).trans ?_
      rw [show l * H * N = ∑ i, ∑ j, l * ‖h i j‖ * N by simp only [H, Finset.mul_sum, Finset.sum_mul]]
      refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      calc ‖y i‖ * ‖(p i)⁻¹ * h i j * p j‖ * ‖y j‖ = ‖(p i)⁻¹ * h i j * p j‖ * (‖y i‖ * ‖y j‖) := by ring
        _ ≤ l * ‖h i j‖ * N := mul_le_mul (small i j) (two i j) (by positivity) (by positivity)
    rw [expand, Complex.add_re]
    have := (abs_le.mp ((Complex.abs_re_le_norm _).trans second)).1
    nlinarith
  · rw [moved]
    have e : (fun i => p i * L y i) = flow e h fun j => p j * y j := funext fun i => by simp only [L, mul_inv_cancel_left₀ (p0 i)]
    rw [e]
    exact grows _

#print axioms form_add
#print axioms form_smul
#print axioms form_conj
#print axioms form_line
#print axioms touches
#print axioms outward
#print axioms nowhere
end Outgrow
