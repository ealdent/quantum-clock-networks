import SliceWaveSharpCausal
/-! # A three-dimensional massive scalar field with a normalized box profile -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open LocalAction.Torus (chord chord_gt_iff)
variable {δ : ℝ}

abbrev Momentum := Fin 3 → ℤ

def sizes (δ : ℝ) {d : ℕ} (k : Fin d → ℤ) : ℝ := ∏ i, weight δ (k i)

theorem sizes_nonneg (δ : ℝ) {d : ℕ} (k : Fin d → ℤ) : 0 ≤ sizes δ k :=
  Finset.prod_nonneg (fun _ _ => weight_pos _ _)

theorem sizes_le (hd : 0 < δ) (hu : δ ≤ 1) {d : ℕ} (k : Fin d → ℤ) : sizes δ k ≤ 1 :=
  Finset.prod_le_one (fun _ _ => weight_pos _ _) (fun _ _ => weight_le hd hu _)

theorem sizes_sum (hd : 0 < δ) (hu : δ ≤ 1) (d : ℕ) :
    HasSum (fun k : Fin d → ℤ => sizes δ k) ((π/δ)^d) := by
  induction d with
  | zero =>
    simp [sizes]
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d+1) => ℤ)
    have h := weight_sum hd hu
    have h' := h.mul ih (h.summable.mul_of_nonneg ih.summable
      (fun n => weight_pos _ n) (fun k => sizes_nonneg _ k))
    rw [pow_succ']
    apply e.hasSum_iff.mp
    refine h'.congr_fun fun k => ?_
    simp only [Function.comp_apply,sizes,Fin.prod_univ_succ (n:=d),e,
      Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]

theorem sizes_neg (δ : ℝ) (k : Momentum) : sizes δ (-k) = sizes δ k := by
  simp only [sizes,Pi.neg_apply,weight_neg]

theorem sizes_zero (hd : 0 < δ) (hu : δ ≤ 1) : sizes δ (0 : Momentum) = 1 := by
  simp only [sizes,Pi.zero_apply,weight_zero hd hu,Finset.prod_const_one]

def freq (k : Momentum) : ℝ := Real.sqrt (1 + ∑ i, (k i:ℝ)^2)

theorem freq_ge (k : Momentum) : 1 ≤ freq k := by
  rw [freq,Real.le_sqrt (by norm_num) (by positivity),one_pow]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

theorem freq_pos (k : Momentum) : 0 < freq k := zero_lt_one.trans_le (freq_ge _)

theorem freq_neg (k : Momentum) : freq (-k) = freq k := by
  simp only [freq,Pi.neg_apply,Int.cast_neg,neg_sq]

theorem freq_zero : freq 0 = 1 := by simp [freq]

theorem freq_coord (k : Momentum) (i : Fin 3) : |(k i:ℝ)| ≤ freq k := by
  rw [freq,Real.le_sqrt (abs_nonneg _) (by positivity),sq_abs]
  exact (Finset.single_le_sum (f:=fun i => (k i:ℝ)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)

def angle (k : Momentum) (x : X) : ℝ := ∑ i, (k i:ℝ)*x i

theorem angle_add (k : Momentum) (x y : X) : angle k (x+y) = angle k x + angle k y := by
  simp only [angle,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem angle_sub (k : Momentum) (x y : X) : angle k (x-y) = angle k x - angle k y := by
  simp only [angle,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

theorem angle_neg (k : Momentum) (x : X) : angle (-k) x = - angle k x := by
  simp only [angle,Pi.neg_apply,Int.cast_neg,neg_mul,Finset.sum_neg_distrib]

theorem angle_flip (k : Momentum) (x : X) : angle k (-x) = - angle k x := by
  simp only [angle,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib]

theorem angle_plus (k l : Momentum) (x : X) : angle (k+l) x = angle k x + angle l x := by
  simp only [angle,Pi.add_apply,Int.cast_add,add_mul,Finset.sum_add_distrib]

def kernel (δ t : ℝ) (x : X) (k : Momentum) : ℂ :=
  (waveTime (freq k) t:ℂ) * (phase (angle k x) * (sizes δ k:ℂ))

theorem kernel_sum (hd : 0 < δ) (hu : δ ≤ 1) (t : ℝ) (x : X) :
    Summable (kernel δ t x) := by
  refine Summable.of_norm_bounded (sizes_sum hd hu 3).summable ?_
  intro k
  rw [kernel,norm_mul,norm_mul,phase_norm,one_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sizes_nonneg _ _)]
  refine mul_le_of_le_one_left (sizes_nonneg _ _) ?_
  rw [waveTime,abs_div,abs_of_pos (freq_pos _),div_le_one (freq_pos _)]
  exact (Real.abs_sin_le_one _).trans (freq_ge _)

#print axioms sizes_sum
#print axioms freq_coord
#print axioms kernel_sum
end ADM.Slice.WaveSharp
