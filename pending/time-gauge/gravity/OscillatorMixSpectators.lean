import OscillatorMixBlocks

/-! # Exponential reweighting using independent smooth spectator directions -/
noncomputable section
namespace ADM.Quantum.HalfFock.Oscillator.Mix
open TorusSpace Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology NNReal
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2200


def dir (a : ℝ) := a • Moments.axis 0
def tag (t : ℝ) (i : ℕ) := Real.sqrt t • Moments.axis (i+1)

theorem tag_dot {t : ℝ} (ht : 0 ≤ t) (i j : ℕ) :
    B (tag t i) (tag t j) = if i=j then (t:ℂ) else 0 := by
  rw [tag,tag,B_smul_left,B_smul]
  split
  · subst j
    rw [Moments.axis_unit,mul_one,←sq,←Complex.ofReal_pow,Real.sq_sqrt ht]
  · rw [Moments.axis_orth (by omega),mul_zero,mul_zero]

theorem tag_null (t : ℝ) (i : ℕ) (a x : ℝ) : B (tag t i) (x • dir a) = 0 := by
  rw [tag,dir,B_smul_left,B_smul,B_smul,Moments.axis_orth (by omega),mul_zero,mul_zero,mul_zero]

theorem tag_other (t : ℝ) (i : ℕ) (a x : ℝ) : B (x • dir a) (tag t i) = 0 :=
  (B_symm _ _).trans (tag_null t i a x)

theorem tagged {t : ℝ} (ht : 0 ≤ t) (κ : ℝ) (s : ℝ≥0)
    (i j : ℕ) (a b c d x : ℝ) :
    twisted κ s (tag t i + x • dir a) (x • dir b) (tag t j + x • dir c) (x • dir d) =
      if i=j then twisted κ s (x • dir a) (x • dir b) (x • dir c) (x • dir d)
      else (weight t s:ℂ) * twisted κ s (x • dir a) (x • dir b) (x • dir c) (x • dir d) := by
  simp only [exp_tilt,tilt,symp,B_sub_left,B_sub,B_add_left,B_add,tag_dot ht,tag_null,tag_other]
  by_cases h : i = j
  · subst j
    simp only [if_true]
    congr 1
    ring
  · simp only [if_neg h,if_neg (Ne.symm h),if_true,weight,Complex.ofReal_exp,
      Complex.ofReal_mul,Complex.ofReal_neg,←Complex.exp_add]
    congr 1
    ring

/-- Reweighted matrix entry at squared probe amplitude x. -/
def entry (κ : ℝ) (μ : Measure ℝ≥0) (t x a b c d : ℝ) :=
  ∫ s : ℝ≥0, (weight t s:ℂ) *
    Complex.exp ((x:ℂ)*tilt κ s (dir a) (dir b) (dir c) (dir d)) ∂μ

theorem Valid.weighted {κ t : ℝ} {μ : Measure ℝ≥0} (h : Valid κ μ)
    (ht : 0 < t) {x : ℝ} (hx : 0 ≤ x) {ι : Type} [Fintype ι]
    (a b : ι → ℝ) (c : ι → ℂ) :
    0 ≤ (∑ i, ∑ j, conj (c i)*c j*entry κ μ t x (a i) (b i) (a j) (b j)).re := by
  let f (i : ι) := Real.sqrt x • dir (a i)
  let g (i : ι) := Real.sqrt x • dir (b i)
  refine Valid.blocks h (fun n i => tag t n + f i) (fun _ i => g i) c
    (∑ i, ∑ j, conj (c i)*c j*kernel κ μ (f i) (g i) (f j) (g j)) _ ?_
  intro i j
  unfold f g
  simp only [kernel,entry,tagged ht.le,twisted_scale κ _ hx]
  split <;> rfl

#print axioms tagged
#print axioms Valid.weighted
end ADM.Quantum.HalfFock.Oscillator.Mix
