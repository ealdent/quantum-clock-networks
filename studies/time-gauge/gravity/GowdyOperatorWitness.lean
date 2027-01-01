import GowdyOperatorProbe
import GowdyOperatorMotion

/-!
# The derivative cannot be represented by a vector even against the common core
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical Renorm Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

open UV (freq freq_pos)

theorem avg_left (v : Sector) (x : fixed) : ⟪avgMap v,x⟫_ℂ = period * ⟪v,x.val⟫_ℂ := by
  change ⟪projected v,x⟫_ℂ = _
  rw [←inner_conj_symm,inner_projected,map_mul,Complex.conj_ofReal,inner_conj_symm]
  rfl

theorem sees (x : test) (hx : x ≠ 0) : ∃ w, ⟪gen w,x.val.val⟫_ℂ ≠ 0 := by
  by_contra! h
  have e : ⟪x.val.val,x.val.val⟫_ℂ = 0 :=
    gen_induction (P := fun y => ⟪y,x.val.val⟫_ℂ = 0) x.val.val
      (isClosed_eq (by fun_prop) continuous_const) h (inner_zero_left _)
      (fun a b p q => by simp only [inner_add_left,p,q,add_zero])
      (fun c a p => by simp only [inner_smul_left,p,mul_zero])
  exact hx (Subtype.ext (Subtype.ext (inner_self_eq_zero.mp e)))

theorem probe_coefficient (A : Prescription) {x : test} (w : Modes) {i : ℕ}
    (hi : EmptyAt x i) (hw : w.val i = origin) :
    ⟪avgMap (probeAt w i),A.evaluate x⟫_ℂ =
      period * ((A.F i).pair * (2 * signal * ⟪gen w,x.val.val⟫_ℂ)) := by
  have h := hi.coefficient A (avgMap (probeAt w i)) (project_odd w i)
  change _ = _ * ⟪avgMap (probeAt w i),insertPair i x.val⟫_ℂ at h
  rw [h,avg_left]
  change 2 * (A.F i).pair * (period * ⟪probeAt w i,flipAt i x.val.val⟫_ℂ) = _
  rw [probe_overlap w i hw hi.even]
  ring

variable {s a t : ℝ}

theorem probe_deriv (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)
    {x : test} (w : Modes) {i : ℕ} (hi : EmptyAt x i) (hw : w.val i = origin)
    (c : ℝ → ℂ) :
    HasDerivAt (fun u => ⟪avgMap (probeAt w i),corrected s a x c u⟫_ℂ)
      (period * ((raw (freq i) s t).pair * (2 * signal * ⟪gen w,x.val.val⟫_ℂ))) t := by
  refine (((integrated_pair_deriv (freq_pos i) s ha ht).mul_const
    (2 * signal * ⟪gen w,x.val.val⟫_ℂ)).const_mul period).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  have h : ⟪avgMap (probeAt w i),x.val⟫_ℂ = 0 := odd_even (project_odd w i) hi.even
  rw [corrected,motion_eq hs ha hu,inner_add_right,inner_smul_right,h,mul_zero,add_zero,
    probe_coefficient _ w hi hw]
  rfl

theorem no_test_derivative (hs : 0 < s) (ha : 0 < a) (ht : 0 < t)
    (x : test) (hx : x ≠ 0) (c : ℝ → ℂ) :
    ¬∃ v : fixed, ∀ y : test, HasDerivAt (fun u => ⟪y.val,corrected s a x c u⟫_ℂ)
      ⟪y.val,v⟫_ℂ t := by
  rintro ⟨v,hv⟩
  obtain ⟨w,hw⟩ := sees x hx
  let z := 2 * signal * ⟪gen w,x.val.val⟫_ℂ
  have hz : z ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) signal_ne) hw
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((empty_tail x).and
    (show ∀ᶠ i in atTop, w.val i = origin from eventually_atTop.mpr w.property))
  have h (i : ℕ) (hi : N ≤ i) :
      ⟪probeAt w i,v.val⟫_ℂ = (raw (freq i) s t).pair * z := by
    have hi₁ := (hN i hi).1
    have hi₂ := (hN i hi).2
    have e := (hv ⟨_,project_probe w i hi₂⟩).unique (probe_deriv hs ha ht w hi₁ hi₂ c)
    change ⟪avgMap (probeAt w i),v⟫_ℂ = _ at e
    rw [avg_left] at e
    exact mul_left_cancel₀ period_ne e
  have he := (probe_orthonormal w N (fun i hi => (hN i hi).2)).inner_products_summable v.val
  apply pair_not_summable hs ht
  apply (summable_nat_add_iff N).mp
  refine (he.mul_right (‖z‖^2)⁻¹).congr fun i => ?_
  dsimp only
  rw [h _ (Nat.le_add_left N i),norm_mul,mul_pow,mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hz)),mul_one]

#print axioms avg_left
#print axioms sees
#print axioms probe_coefficient
#print axioms probe_deriv
#print axioms no_test_derivative
end ADM.Gowdy.Operator
