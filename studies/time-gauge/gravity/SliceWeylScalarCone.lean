import SliceWeylScalarLine

/-! # The massless T³ velocity kernel for general separable data -/

noncomputable section
namespace ADM.Slice.Tidal.Scalar
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
open WaveSharp
open LocalAction.Torus (chord chord_gt_iff)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

def omega (k : Momentum) : ℝ := Real.sqrt (∑ i, (k i:ℝ)^2)

@[simp] theorem omega_zero : omega 0 = 0 := by simp [omega]

theorem omega_sq (k : Momentum) : omega k ^ 2 = ∑ i, (k i:ℝ)^2 :=
  Real.sq_sqrt (by positivity)

/-- Products of absolutely summable coefficients in any finite number of axes. -/
theorem product_sum {d : ℕ} {a : Fin d → ℤ → ℂ} (ha : ∀ i, Summable (a i)) :
    Summable (fun k : Fin d → ℤ => ∏ i, a i (k i)) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d+1) => ℤ)
    have ht := ih (a:=fun i => a i.succ) (fun i => ha i.succ)
    have hs := summable_mul_of_summable_norm (ha 0).norm ht.norm
    apply e.summable_iff.mp
    refine hs.congr fun k => ?_
    simp only [Function.comp_apply,Fin.prod_univ_succ (n:=d),e,
      Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]

variable {δ t : ℝ} {x y : X} {a : Fin 3 → ℤ → ℂ}

/-- Absolute summability without support hypotheses. -/
theorem kernel_axes_sum (ha : ∀ i, Summable (a i)) (t : ℝ) (x : X) :
    Summable (fun k : Momentum => (∏ i, a i (k i)) * phase (angle k x) *
      (sincTime (omega k) t : ℂ)) := by
  refine Summable.of_norm_bounded ((product_sum ha).norm.mul_right |t|) ?_
  intro k
  rw [norm_mul,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (sincTime_bound _ _) (norm_nonneg _)

theorem kernel_sum {a : ℤ → ℂ} (ha : Summable a) (t : ℝ) (x : X) :
    Summable (fun k : Momentum => (∏ i, a (k i)) * phase (angle k x) *
      (sincTime (omega k) t : ℂ)) := kernel_axes_sum (fun _ => ha) t x

/-- Only the initial data in the separating coordinate need a support assumption. -/
theorem cone_axis (ha : ∀ i, Summable (a i)) (i : Fin 3)
    (hz : ∀ z : ℝ, δ < |Real.sin (z/2)| → ∑' n : ℤ, a i n * phase (n*z) = 0)
    (h : δ + |t|/2 < |Real.sin (x i/2)|) :
    HasSum (fun k : Momentum => (∏ j, a j (k j)) * phase (angle k x) *
      (sincTime (omega k) t : ℂ)) 0 := by
  have hs := (WaveSharp.cut i).summable_iff.mpr (kernel_axes_sum ha t x)
  rw [← (WaveSharp.cut i).hasSum_iff]
  refine hs.hasSum_iff.mpr ?_
  rw [hs.tsum_prod]
  refine (tsum_congr (g:=fun _ : WaveSharp.Plane => (0:ℂ)) ?_).trans tsum_zero
  intro p
  let M := ∑ j, (p j : ℝ)^2
  let b := ∑ j, (p j : ℝ) * x (i.succAbove j)
  let v := ∏ j, a (i.succAbove j) (p j)
  have hm : 0 ≤ M := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hu := (causal_line (ha i) hz hm h).mul_right (phase b * v)
  rw [zero_mul] at hu
  apply HasSum.tsum_eq
  refine hu.congr_fun fun n => ?_
  have hw : omega (WaveSharp.cut i (p,n)) = lineFreq M n := by
    rw [omega,Fin.sum_univ_succAbove _ i,cut_here]
    simp only [cut_else,lineFreq,M]
    rw [add_comm]
  have hb : angle (WaveSharp.cut i (p,n)) x = n*x i + b := by
    rw [angle,Fin.sum_univ_succAbove _ i,cut_here]
    simp only [cut_else,b]
  have hv : (∏ j, a j (WaveSharp.cut i (p,n) j)) = a i n * v := by
    rw [Fin.prod_univ_succAbove _ i,cut_here]
    simp only [cut_else,v]
  simp only [Function.comp_apply,hw,hb,hv,phase_add]
  ring

theorem cone_axes (ha : ∀ i, Summable (a i))
    (hz : ∀ i (z : ℝ), δ < |Real.sin (z/2)| → ∑' n : ℤ, a i n * phase (n*z) = 0)
    (h : δ + |t|/2 < chord x y) :
    HasSum (fun k : Momentum => (∏ i, a i (k i)) * phase (angle k (x-y)) *
      (sincTime (omega k) t : ℂ)) 0 := by
  obtain ⟨i,hi⟩ := chord_gt_iff.mp h
  exact cone_axis ha i (hz i) hi

theorem cone_zero {a : ℤ → ℂ} (ha : Summable a)
    (hz : ∀ z : ℝ, δ < |Real.sin (z/2)| → ∑' n : ℤ, a n * phase (n*z) = 0)
    (h : δ + |t|/2 < chord x y) :
    HasSum (fun k : Momentum => (∏ i, a (k i)) * phase (angle k (x-y)) *
      (sincTime (omega k) t : ℂ)) 0 :=
  cone_axes (a:=fun _ => a) (fun _ => ha) (fun _ => hz) h

#print axioms product_sum
#print axioms kernel_axes_sum
#print axioms cone_axis
#print axioms cone_axes
#print axioms cone_zero
end ADM.Slice.Tidal.Scalar
