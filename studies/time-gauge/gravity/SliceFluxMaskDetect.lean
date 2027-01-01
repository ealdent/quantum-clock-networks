import SliceFluxMask

/-! # Arbitrarily small masks at rational centers separate smooth functions -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


open TorusSpace
open Quantum
open Quantum.LatticeTT (Lattice turn freq pol pol_pair pol_tt turn_skew turn_twice
  freq_pos freq_sq orthogonalPartner)
open scoped Real
set_option maxRecDepth 3500
variable {p q : Lattice} {T : R} {w r : ℝ}
theorem mask_detects {f : R} {q : Center} (h : 0 < eval (liftCenter q) f) :
    ∀ᶠ n in atTop, 0 < avg (f * mask q n) := by
  have hv : ∀ᶠ y in 𝓝 (liftCenter q), 0 < eval y f :=
    (smooth f).continuous.continuousAt.eventually (lt_mem_nhds h)
  obtain ⟨r,hr,hb⟩ := Patch.tube hv (fun _ _ e k => k.trans_eq (e f))
  filter_upwards [amount_zero.eventually (gt_mem_nhds hr)] with n hn
  apply avg_pos_of_point _ _ (liftCenter q)
  · rwa [map_mul,mask_center,mul_one]
  intro y
  rw [map_mul]
  rcases le_or_gt (amount n) (eval y (Patch.gauge (liftCenter q))) with he|he
  · rw [mask_off q n y he,mul_zero]
  exact mul_nonneg (hb y (he.trans hn)).le (mask_mem _ _ _).1

theorem mask_zero {f : R} (h : ∀ q : Center, ∀ᶠ n in atTop, avg (f * mask q n) = 0) :
    f = 0 := by
  apply eval_ext
  intro x
  rw [map_zero]
  refine center_dense.induction_on x (p:=fun y => eval y f = 0)
    (isClosed_eq (smooth f).continuous continuous_const) ?_
  intro q
  rcases lt_trichotomy (eval (liftCenter q) f) 0 with hn|he|hp
  · have hm : 0 < eval (liftCenter q) (-f) := by rwa [map_neg,neg_pos]
    obtain ⟨n,ha,hb⟩ := ((mask_detects hm).and (h q)).exists
    have hu : -f * mask q n = -(f * mask q n) := by ring
    rw [hu,map_neg,hb,neg_zero] at ha
    exact (lt_irrefl _ ha).elim
  · exact he
  obtain ⟨n,ha,hb⟩ := ((mask_detects hp).and (h q)).exists
  exact (ne_of_gt ha hb).elim

theorem mask_equal {f g : R} (h : ∀ q : Center, ∀ᶠ n in atTop,
    4 * avg (f * mask q n) = 4 * avg (g * mask q n)) :
    ∀ a, 4 * avg (f * a) = 4 * avg (g * a) := by
  have e : f = g := by
    apply sub_eq_zero.mp
    apply mask_zero
    intro q
    filter_upwards [h q] with n hn
    rw [sub_mul,map_sub,sub_eq_zero]
    exact mul_left_cancel₀ (by norm_num : (4:ℝ) ≠ 0) hn
  rw [e]
  exact fun _ => rfl
#print axioms mask_detects
#print axioms mask_zero
#print axioms mask_equal

end ADM.Slice.GraphFlux.ProperNormal
