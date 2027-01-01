import SliceConeCoefficientsAnalytic

/-! # Signed readings from the first variation at the characteristic endpoint -/
noncomputable section
namespace ADM.Slice.Cone
open Pair Filter Set
open scoped Topology
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1200000

variable {ι : Type} {r a b : ι → ℝ} {i : ι} {A B M t : ℝ}

private theorem even_derivative {f : ℝ → ℝ} (h : DifferentiableAt ℝ f 0)
    (he : ∀ s : ℝ, f (-s) = f s) : HasDerivAt f 0 0 := by
  have hm := h.hasDerivAt.comp_of_eq 0 (hasDerivAt_id' (0:ℝ)).neg (by simp)
  have ht : HasDerivAt f (deriv f 0 * -1) 0 := by
    simpa only [Function.comp_def,Pi.neg_apply,he] using hm
  exact h.hasDerivAt.congr_deriv (by linarith only [h.hasDerivAt.unique ht])

theorem deriv_core (ha : A ≤ M) (hb : B < A) : HasDerivAt (core M A B) 0 0 := by
  apply even_derivative (analytic_core ha hb (left_mem_Icc.mpr zero_le_one)).differentiableAt
  intro s
  simp only [core,rad,shiftDen,neg_sq]

theorem derivU (r : ι → ℝ) (ha : a i ≤ M) (hb : b i < a i) :
    HasDerivAt (fun s => speedU r a b M s i) (reading r a b M i) 0 := by
  have hd := deriv_core ha hb
  by_cases he : a i = M
  · simpa [speedU,left,he,reading] using
      (((hasDerivAt_id' (0:ℝ)).const_mul (r i)).fun_mul hd)
  · simpa [speedU,left,he,reading] using hd.const_mul (r i)

private theorem deriv_cube (M A : ℝ) :
    HasDerivAt (fun s => right M A s ^ 3) 0 0 := by
  by_cases he : A = M
  · simpa [right,he] using (hasDerivAt_const (0:ℝ) (1:ℝ))
  · simpa [right,he] using (hasDerivAt_id' (0:ℝ)).fun_pow 3

theorem derivV (r : ι → ℝ) (ha : a i ≤ M) (hb : b i < a i) :
    HasDerivAt (fun s => speedV r a b M s i) 0 0 := by
  have hc : core M (a i) (b i) 0 ≠ 0 :=
    (core_pos ha hb (left_mem_Icc.mpr zero_le_one)).ne'
  have hd := ((deriv_cube M (a i)).const_mul (r i * (a i - b i) ^ 2)).div
    ((deriv_core ha hb).fun_pow 3) (pow_ne_zero 3 hc)
  simpa only [zero_mul,mul_zero,zero_div,sub_zero] using hd

theorem valueV (r : ι → ℝ) (ha : a i ≤ M) (hb : b i < a i) :
    speedV r a b M 0 i = reading r a b M i := by
  by_cases he : a i = M
  · have hc := (core_pos ha hb (left_mem_Icc.mpr zero_le_one)).ne'
    have hq : core M (a i) (b i) 0 ^ 2 = a i - b i := by
      rw [core_sq ha hb (left_mem_Icc.mpr zero_le_one)]
      simp [rad,shiftDen,he]
    rw [speedV,reading,if_pos he,right,if_pos he,← hq]
    field_simp
  · simp [speedV,reading,right,he]

theorem derivW (r : ι → ℝ) (ha : a i ≤ M) (hb : b i < a i) :
    HasDerivAt (fun s => speedW r a b M s i) (reading r a b M i ^ 2) 0 := by
  simp_rw [← speed_product]
  simpa only [valueV r ha hb,mul_zero,add_zero,sq] using
    (derivU r ha hb).fun_mul (derivV r ha hb)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {P : ι → Pair.Op E} {S : Finset ι}

theorem regular_variance (ha : ∀ i ∈ S, a i ≤ M) (hb : ∀ i ∈ S, b i < a i)
    (h : ∀ᶠ t in 𝓝 (1:ℝ),
      weighted S P (speedU r a b M t) * weighted S P (speedV r a b M t) =
        weighted S P (speedW r a b M t)) :
    weighted S P (reading r a b M) * weighted S P (reading r a b M) =
      weighted S P (fun i => reading r a b M i ^ 2) :=
  derivative (u := speedU r a b M) (v := speedV r a b M) (w := speedW r a b M)
    (p := reading r a b M)
    (fun _ ht i hi => analyticU r (ha i hi) (hb i hi) ht)
    (fun _ ht i hi => analyticV r (ha i hi) (hb i hi) ht)
    (fun _ ht i hi => analyticW r (ha i hi) (hb i hi) ht)
    (fun i hi => derivU r (ha i hi) (hb i hi))
    (fun i hi => derivV r (ha i hi) (hb i hi))
    (fun i hi => derivW r (ha i hi) (hb i hi))
    (fun i hi => valueV r (ha i hi) (hb i hi)) h

#print axioms deriv_core
#print axioms derivU
#print axioms derivV
#print axioms valueV
#print axioms derivW
#print axioms regular_variance
end ADM.Slice.Cone
