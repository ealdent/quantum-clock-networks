import Answers

/- **A classical mode as a factor.** If the portrait of a state is multiplied by the number of one mode, the result can be the portrait of a state again. The file finds out how the operator of a classical observable changes this factor: only by the operator of the derivative of the observable. This holds exactly, without any small rest. -/
namespace Marked
open MeasureTheory Filter Topology Fading Portrait Answers
open scoped InnerProductSpace ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The sum that belongs to the overlap of a function and a portrait. -/
theorem overlap {f : (ι → ℂ) → ℂ} (hf : MemLp f 2 (area ι)) (x : State ι) : Integrable (fun z => conj (f z) * look x z) (area ι) ∧ ⟪hf.toLp f, (x : Canvas ι)⟫_ℂ = ∫ z, conj (f z) * look x z ∂(area ι) := by
  have e : ∀ᵐ z ∂(area ι), conj (hf.toLp f z) * (x : Canvas ι) z = conj (f z) * look x z := by
    filter_upwards [hf.coeFn_toLp, look_is x] with z h1 h2
    rw [h1, h2]
  refine ⟨?_, by rw [field_inner]; exact integral_congr_ae e⟩
  refine (L2.integrable_inner (𝕜 := ℂ) (hf.toLp f) (x : Canvas ι)).congr ?_
  filter_upwards [e] with z h
  rw [RCLike.inner_apply, mul_comm, h]

/-- **The derivative of an observable for each mode**: half of the sum of the derivative along the real numbers and `i` times the one along the imaginary numbers. -/
def Slopes (F : (ι → ℂ) → ℂ) (F' : ι → (ι → ℂ) → ℂ) : Prop := ∀ k, ∃ F₁ F₂ : (ι → ℂ) → ℂ, Continuous F₁ ∧ Continuous F₂ ∧ (∃ B, ∀ z, ‖F₁ z‖ ≤ B ∧ ‖F₂ z‖ ≤ B) ∧
  (∀ z, HasDerivAt (fun s : ℝ => F (z + s • step k)) (F₁ z) 0) ∧ (∀ z, HasDerivAt (fun s : ℝ => F (z + s • side k)) (F₂ z) 0) ∧ ∀ z, F' k z = (F₁ z + Complex.I * F₂ z) / 2

omit [Fintype ι] in
theorem Slopes.mild {F : (ι → ℂ) → ℂ} {F' : ι → (ι → ℂ) → ℂ} (h : Slopes F F') (k : ι) : Mild (F' k) := by
  obtain ⟨F₁, F₂, c₁, c₂, ⟨B, hB⟩, -, -, e⟩ := h k
  rw [show F' k = fun z => (F₁ z + Complex.I * F₂ z) / 2 from funext e]
  refine ⟨by fun_prop, B, fun z => ?_⟩
  rw [norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  linarith [(hB z).1, (hB z).2]

variable {F : (ι → ℂ) → ℂ} {F' : ι → (ι → ℂ) → ℂ} (hF : Mild F) (h : Slopes F F')
include hF h

/-- The factor `z k - w k` next to the portrait of `w` does the same as the derivative of the observable. -/
theorem factor (k : ι) (w : ι → ℂ) (x : State ι) :
    Integrable (fun z => conj (bell w z) * ((z k - w k) * F z * look x z)) (area ι) ∧ Integrable (fun z => conj (bell w z) * (F' k z * look x z)) (area ι) ∧
    ∫ z, conj (bell w z) * ((z k - w k) * F z * look x z) ∂(area ι) = ∫ z, conj (bell w z) * (F' k z * look x z) ∂(area ι) := by
  have mk := h.mild k
  obtain ⟨cF, C, hC⟩ := hF
  obtain ⟨cF', C', hC'⟩ := mk
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have C0' : 0 ≤ C' := (norm_nonneg _).trans (hC' 0)
  have m1 : MemLp (fun z => conj ((z k - w k) * F z) * bell w z) 2 (area ι) := bell_square w (by fun_prop) (B := (1 + ‖w k‖) * C) fun z => by
    rw [RCLike.norm_conj, norm_mul]
    have a : ‖z k - w k‖ ≤ (1 + ‖w k‖) * (1 + ‖z‖) := (norm_sub_le _ _).trans (by nlinarith [norm_le_pi_norm z k, norm_nonneg (w k), norm_nonneg z, mul_nonneg (norm_nonneg (w k)) (norm_nonneg z)])
    calc _ ≤ ((1 + ‖w k‖) * (1 + ‖z‖)) * C := mul_le_mul a (hC z) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have m2 : MemLp (fun z => conj (F' k z) * bell w z) 2 (area ι) := bell_square w (by fun_prop) (B := C') fun z => by
    rw [RCLike.norm_conj]
    exact (hC' z).trans (le_mul_of_one_le_right C0' (by linarith [norm_nonneg z]))
  have e1 : ∀ y : State ι, (fun z => conj (conj ((z k - w k) * F z) * bell w z) * look y z) = fun z => conj (bell w z) * ((z k - w k) * F z * look y z) := fun y => funext fun z => by
    rw [map_mul, Complex.conj_conj]; ring
  have e2 : ∀ y : State ι, (fun z => conj (conj (F' k z) * bell w z) * look y z) = fun z => conj (bell w z) * (F' k z * look y z) := fun y => funext fun z => by
    rw [map_mul, Complex.conj_conj]; ring
  have o1 := fun y => overlap m1 y
  have o2 := fun y => overlap m2 y
  simp only [e1] at o1
  simp only [e2] at o2
  refine ⟨(o1 x).1, (o2 x).1, ?_⟩
  rw [← (o1 x).2, ← (o2 x).2, ← sub_eq_zero, ← inner_sub_left]
  -- it is enough to look at the portraits `bell v`
  set d := m1.toLp _ - m2.toLp _
  have all : room ι ≤ (Submodule.span ℂ {d})ᗮ := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) (Submodule.isClosed_orthogonal _)
    rintro _ ⟨v, rfl⟩
    show drawn v ∈ (Submodule.span ℂ {d})ᗮ
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    show ⟪d, ((point v : State ι) : Canvas ι)⟫_ℂ = 0
    rw [inner_sub_left, (o1 (point v)).2, (o2 (point v)).2, sub_eq_zero]
    have l : ∀ z, look (point v) z = bell v z := fun z => drawn_drawn z v
    obtain ⟨F₁, F₂, c₁, c₂, ⟨B, hB⟩, d₁, d₂, e⟩ := h k
    have B0 : 0 ≤ B := (norm_nonneg _).trans (hB 0).1
    have t := traded (fun k => conj (v k)) w k cF c₁ c₂ d₁ d₂ (B := max B C) (fun z => (hC z).trans ((le_max_right B C).trans (le_mul_of_one_le_right (B0.trans (le_max_left _ _)) (by linarith [norm_nonneg z])))) (fun z => (hB z).1.trans (le_max_left _ _)) fun z => (hB z).2.trans (le_max_left _ _)
    have r1 : ∀ z, conj (bell w z) * ((z k - w k) * F z * look (point v) z) = Complex.exp (-((square w + square v) / 2)) * (curve (fun k => conj (v k)) w z * ((z k - w k) * F z)) := fun z => by
      rw [l]
      linear_combination ((z k - w k) * F z) * bells w v z
    have r2 : ∀ z, conj (bell w z) * (F' k z * look (point v) z) = Complex.exp (-((square w + square v) / 2)) * (curve (fun k => conj (v k)) w z * ((F₁ z + Complex.I * F₂ z) / 2)) := fun z => by
      rw [l, e]
      linear_combination ((F₁ z + Complex.I * F₂ z) / 2) * bells w v z
    simp only [r1, r2]
    rw [integral_const_mul, integral_const_mul, area_sum, area_sum, t]
  exact (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (all x.2))

omit hF h

/-- The portrait of `y` is the portrait of `x` times the number of the mode `k`. -/
def Mark (k : ι) (x y : State ι) : Prop := ∀ w, look y w = w k * look x w

/-- **An observable changes the factor only by its derivative.** -/
theorem mark_seen (hF : Mild F) (h : Slopes F F') {k : ι} {x y : State ι} (m : Mark k x y) : Mark k (seen F hF x) (seen F hF y - seen (F' k) (h.mild k) x) := fun w => by
  obtain ⟨i1, i2, e⟩ := factor hF h k w x
  have s : look (seen F hF y - seen (F' k) (h.mild k) x) w = look (seen F hF y) w - look (seen (F' k) (h.mild k) x) w := inner_sub_right _ _ _
  have i3 : Integrable (fun z => w k * (conj (bell w z) * (F z * look x z))) (area ι) := by
    obtain ⟨cF, C, hC⟩ := hF
    have m3 : MemLp (fun z => conj (F z) * bell w z) 2 (area ι) := bell_square w (by fun_prop) (B := C) fun z => by
      rw [RCLike.norm_conj]
      exact (hC z).trans (le_mul_of_one_le_right ((norm_nonneg _).trans (hC 0)) (by linarith [norm_nonneg z]))
    refine ((overlap m3 x).1.const_mul (w k)).congr (Eventually.of_forall fun z => ?_)
    show w k * (conj (conj (F z) * bell w z) * look x z) = _
    rw [map_mul, Complex.conj_conj]; ring
  rw [s, seen_look, seen_look, seen_look, ← e, sub_eq_iff_eq_add, ← integral_const_mul, ← integral_add i3 i1]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show conj (bell w z) * (F z * look y z) = _
  rw [m z]
  ring

/-- A number that depends on the number of modes only: how far a quantum state is spread at least. -/
noncomputable def spread (ι : Type*) [Fintype ι] : ℝ := ∫ z : ι → ℂ, (1 + ‖z‖) ^ 2 * Real.exp (-square z) ∂(area ι)

/-- **The state at the point `v` has such a factor**, and there it is `v k`, up to the least spread. -/
theorem mark_point (k : ι) (v : ι → ℂ) : ∃ y : State ι, Mark k (point v) y ∧ ‖y - v k • point v‖ ^ 2 ≤ spread ι := by
  have m : MemLp (fun z : ι → ℂ => z k * bell v z) 2 (area ι) := bell_square v (by fun_prop) (B := 1) fun z => by
    rw [one_mul]
    exact (norm_le_pi_norm z k).trans (by linarith)
  let y : State ι := (room ι).orthogonalProjection (m.toLp _)
  have ly : ∀ w, look y w = w k * bell v w := fun w => by
    have a : look y w = ⟪drawn w, m.toLp _⟫_ℂ := Submodule.inner_orthogonalProjection_eq_of_mem_left (point w) _
    have F1 : Mild (fun _ : ι → ℂ => (1 : ℂ)) := ⟨continuous_const, 1, fun _ => norm_one.le⟩
    have S1 : Slopes (fun _ : ι → ℂ => (1 : ℂ)) fun _ _ => 0 := fun k => ⟨fun _ => 0, fun _ => 0, continuous_const, continuous_const, ⟨0, fun z => by simp⟩, fun z => hasDerivAt_const _ _, fun z => hasDerivAt_const _ _, fun z => by simp⟩
    obtain ⟨i1, -, e⟩ := factor F1 S1 k w (point v)
    have l : ∀ z, look (point v) z = bell v z := fun z => drawn_drawn z v
    simp only [l, zero_mul, mul_zero, integral_zero, mul_one] at e i1
    have i2 : Integrable (fun z => w k * (conj (bell w z) * bell v z)) (area ι) := by
      have h := (overlap (bell_in w) (point v)).1
      simp only [l] at h
      exact h.const_mul _
    have b : ∫ z, conj (bell w z) * bell v z ∂(area ι) = bell v w := by
      have h := (overlap (bell_in w) (point v)).2
      simp only [l] at h
      rw [← h]
      exact drawn_drawn w v
    rw [a, drawn_inner, ← b, ← integral_const_mul, ← sub_eq_zero, ← integral_sub _ i2, ← e]
    · refine integral_congr_ae ?_
      filter_upwards [m.coeFn_toLp] with z hz
      rw [hz]
      ring
    · refine (i1.add i2).congr ?_
      filter_upwards [m.coeFn_toLp] with z hz
      show conj (bell w z) * ((z k - w k) * bell v z) + w k * (conj (bell w z) * bell v z) = conj (bell w z) * m.toLp _ z
      rw [hz]
      ring
  refine ⟨y, fun w => ?_, ?_⟩
  · rw [ly]
    exact congrArg _ (drawn_drawn w v).symm
  rw [state_norm, spread]
  have s : ∀ z, ‖look (y - v k • point v) z‖ ^ 2 ≤ (1 + ‖z - v‖) ^ 2 * Real.exp (-square (z - v)) := fun z => by
    have e : look (y - v k • point v) z = (z k - v k) * bell v z := by
      show ⟪point z, y - v k • point v⟫_ℂ = _
      rw [inner_sub_right, inner_smul_right]
      show look y z - v k * ⟪drawn z, drawn v⟫_ℂ = _
      rw [ly, drawn_drawn]
      ring
    rw [e, norm_mul, mul_pow, bell_size]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (Real.exp_pos _).le
    exact (norm_le_pi_norm (z - v) k).trans (by linarith)
  have i : Integrable (fun z : ι → ℂ => (1 + ‖z - v‖) ^ 2 * Real.exp (-square (z - v))) (area ι) := area_integrable ((flat_square (ι := ι)).comp_sub_right v)
  refine (integral_mono (look_square _) i s).trans_eq ?_
  have t := integral_sub_right_eq_self (μ := (volume : Measure (ι → ℂ))) (fun z : ι → ℂ => (1 + ‖z‖) ^ 2 * Real.exp (-square z)) v
  rw [area, integral_smul_measure, integral_smul_measure, t]

#print axioms overlap
#print axioms Slopes.mild
#print axioms factor
#print axioms mark_seen
#print axioms mark_point
end Marked
