import TorusOrbitFlowCanonical

/-! # Tangent comparison with no continuous source limit -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity InnerProductSpace ComplexConjugate
open AntiWick (Fock Invariant turn)
open AntiWick.Infinite (AllMode neutral component End)
open AntiWick.Infinite.Packet (Labels Localized Initialized)
open TorusAtlas (Atlas Ball Coord)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
variable {F G U : ℝ → Detector} {T D C a s c : ℝ}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {u : Atlas s c}
  {w : Window u a} {α : ℝ → Labels} {ψ : ℝ → ↥neutral}

open Real (exp log)
open AntiWick.Infinite (embed)
open LatticeCharge (Site)
open TorusQuantum (Mode)
variable {A ε η δ b t : ℝ} {R S : Finset Site}

/-- This affine form lets the center be either the exact nonnegative comparison
or its nonnegative cylindrical approximation at error at most ε. -/
def TangentBound (D C ε η y k : ℝ) :=
  ∀ r : ℝ, 0 < r → r ≤ D/exp 1 →
    |k| ≤ C * (log (D/r)-1) * (y+ε) + (C*r+η)

theorem tilt_nonneg (hc : 0 ≤ C) {r : ℝ} (hr : 0 < r) (hu : r ≤ D/exp 1) :
    0 ≤ C * (log (D/r)-1) := by
  have h : exp 1 ≤ D/r := (le_div_iff₀' hr).mpr ((le_div_iff₀ (Real.exp_pos 1)).mp hu)
  have he := Real.log_le_log (Real.exp_pos 1) h
  rw [Real.log_exp] at he
  exact mul_nonneg hc (sub_nonneg.mpr he)

theorem TangentBound.of_phi (hd : 0 < D) (hc : 0 ≤ C) {y k z : ℝ}
    (hz : 0 ≤ z) (he : z ≤ y+ε) (hk : |k| ≤ C*phi D z + η) :
    TangentBound D C ε η y k := by
  intro r hr hu
  have e := mul_le_mul_of_nonneg_left (tangent hd hz hr) hc
  have h := mul_le_mul_of_nonneg_left he (tilt_nonneg hc hr hu)
  linarith only [hk,e,h]

/-- Y may be discontinuous. Only the nearby signed test W is differentiated. -/
structure Witness (D C T ε η : ℝ) (Y W K : ℝ → ℝ) : Prop where
  value : ∀ r, |r| ≤ T → |Y r - W r| ≤ ε
  slope : ∀ r, |r| ≤ T → HasDerivAt W (K r) r
  upper : ∀ r, |r| ≤ T → TangentBound D C ε η (Y r) (K r)

variable {Y W K : ℝ → ℝ}

theorem Witness.reverse (h : Witness D C T ε η Y W K) :
    Witness D C T ε η (fun t => Y (-t)) (fun t => W (-t)) (fun t => -K (-t)) := by
  have v (r : ℝ) (hr : |r| ≤ T) : |-r| ≤ T := by rwa [abs_neg]
  refine ⟨fun r hr => h.value _ (v _ hr),fun r hr => ?_,?_⟩
  · simpa only [Function.comp_def,Pi.neg_apply,mul_neg_one] using
      (h.slope _ (v _ hr)).comp r (hasDerivAt_id' r).neg
  · intro r hr b hb hu
    rw [abs_neg]
    exact h.upper _ (v _ hr) b hb hu

theorem Witness.forward (h : Witness D C T ε η Y W K)
    (hd : 0 < D) (hc : 0 ≤ C) (ha : 0 < A) (hn : 0 ≤ η)
    (ht : 0 ≤ t) (hu : t ≤ T) (he : Y 0 + 3*ε + η*T ≤ A)
    (hs : bound D C T A ≤ D / exp 1) : Y t ≤ bound D C T A := by
  let U := fun r => W r + 2*ε + η*(T-r)
  have H (r : ℝ) (hr : r ∈ Icc 0 t) : |r| ≤ T := by
    rw [abs_of_nonneg hr.1]
    exact hr.2.trans hu
  have ev (r) (hr : r ∈ Icc 0 t) : Y r + ε ≤ U r := by
    have hv := (abs_le.mp (h.value r (H r hr))).2
    unfold U
    linarith only [hv,mul_nonneg hn (sub_nonneg.mpr (hr.2.trans hu))]
  have k (r) (hr : r ∈ Icc 0 t) : HasDerivAt U (K r - η) r := by
    simpa only [sub_eq_add_neg,mul_neg_one,Pi.add_apply,Pi.sub_apply] using
      ((h.slope r (H r hr)).add_const (2*ε)).add
        (((hasDerivAt_id' r).const_sub T).const_mul η)
  have hu₀ : U 0 ≤ A := by
    have h0 := (abs_le.mp (h.value 0 (H 0 (left_mem_Icc.mpr ht)))).1
    unfold U
    linarith
  have hu' : U t ≤ bound D C t A := by
    refine linear_bound hd ha ht (fun r hr => (k r hr).continuousAt.continuousWithinAt)
      hu₀ (G:=fun r => K r - η) (fun r hr => k r (Ioo_subset_Icc_self hr)) ?_
    intro r hr
    have hv := (Ioo_subset_Icc_self hr)
    have hm := slope_nonneg hd ha hc hs (hr.2.le.trans hu)
    have hm' : bound D C r A ≤ D / exp 1 := by
      have hv' := level_one hd ha hc hs (hr.2.le.trans hu)
      rw [bound_eq hd ha,div_eq_mul_inv,← Real.exp_neg]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hv')) hd.le
    have hw := h.upper r (H r hv) _ (bound_pos hd ha C r) hm'
    rw [log_bound hd ha] at hw
    have hj := mul_le_mul_of_nonneg_left (ev r hv) hm
    unfold Osgood.slope at hj ⊢
    linarith only [hw,hj,le_abs_self (K r)]
  have hp := ev t (right_mem_Icc.mpr ht)
  have hε := (abs_nonneg _).trans (h.value t (H t (right_mem_Icc.mpr ht)))
  have h₁ := level_one hd ha hc hs hu
  have hab : A ≤ D := by
    have h0 : 0 < log (D/A) :=
      pos_of_mul_pos_left (zero_lt_one.trans_le h₁) (Real.exp_pos _).le
    exact (one_le_div ha).mp ((Real.log_pos_iff (div_pos hd ha).le).mp h0).le
  have hz : bound D C t A ≤ bound D C T A :=
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (div_pos ha hd) (div_le_one_of_le₀ hab hd.le)
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hu hc)))) hd.le
  exact le_trans (by linarith only [hp,hε] : Y t ≤ U t) (hu'.trans hz)

theorem Witness.control (h : Witness D C T ε η Y W K)
    (hd : 0 < D) (hc : 0 ≤ C) (ha : 0 < A) (hn : 0 ≤ η)
    (he : Y 0 + 3*ε + η*T ≤ A)
    (hs : bound D C T A ≤ D / exp 1) (ht : |t| ≤ T) : Y t ≤ bound D C T A := by
  rcases le_total 0 t with h₀|h₀
  · exact h.forward hd hc ha hn h₀ ((le_abs_self _).trans ht) he hs
  simpa using h.reverse.forward hd hc ha hn (neg_nonneg.mpr h₀)
    ((neg_le_abs _).trans ht) (by simpa) hs

#print axioms TangentBound.of_phi
#print axioms Witness.control
end ADM.Quantum.Osgood
