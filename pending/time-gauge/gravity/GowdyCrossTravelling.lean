import GowdyCrossVacuum
import GowdyCrossRank

/-! # Two nonzero charges can cancel in a genuinely non-diagonal vacuum -/
noncomputable section
namespace ADM.Gowdy.Cross.Canonical
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Cauchy Real Set
open ArealCanonical (Q P)
open ArealForm (u)
open ArealReduction (piAt original)
variable {L R ε m : ℝ} {φ ψ γ φ' ψ' γ' : Field} {d j : Data}

/-- Two travelling initial profiles with equal and opposite total momentum. -/
def travelling (a : ℝ) : Data where
  g := sin
  p x := a * cos x
  g2 := contDiff_sin
  p1 := contDiff_const.mul contDiff_cos

theorem travelling_periodic (a : ℝ) : (travelling a).Circle :=
  ⟨sin_periodic,fun x => by simp [travelling,cos_add_two_pi]⟩

theorem travelling_charge (a : ℝ) : (travelling a).momentum = a*π := by
  unfold Data.momentum
  simp only [travelling,Real.deriv_sin,mul_assoc,← sq,intervalIntegral.integral_const_mul,
    integral_cos_sq]
  have hs : sin (2*π) = 0 := sin_two_pi
  rw [hs,sin_zero]
  ring

theorem travelling_mixed (h : Development 1 1 1 m (travelling 1) (travelling (-1)) φ ψ γ) :
    Riem φ ψ γ 0 1 2 3 (1,0) ≠ 0 ∧ ¬ DiagonalOn φ ψ (𝓝 (1,0)) := by
  have ht := (slice_trace (by norm_num) (by norm_num) (by norm_num)).mp h.slice 0
  norm_num [original,secondOriginal,travelling] at ht
  have hx := h.slice.qx (by norm_num) (by norm_num) h.phi.regular 0
  have hy := h.slice.yx 0
  norm_num [Q,travelling,Real.deriv_sin] at hx hy
  have hn : Riem φ ψ γ 0 1 2 3 (1,0) ≠ 0 := by
    apply (mixed_curvature_ne_iff h.phi.regular h.psi.regular h.metric.smooth.regular _
      zero_lt_one).mpr
    norm_num [jac,ht.2.1,ht.2.2.2,←hx,←hy]
  exact ⟨hn,no_local_diagonal_of_mixed h.phi.regular h.psi.regular h.metric.smooth.regular
    _ zero_lt_one hn⟩

theorem travelling_vacuum (m : ℝ) :
    (travelling 1).momentum = π ∧ (travelling (-1)).momentum = -π ∧
      ∃ φ ψ γ, Development 1 1 1 m (travelling 1) (travelling (-1)) φ ψ γ ∧
        Riem φ ψ γ 0 1 2 3 (1,0) ≠ 0 ∧ ¬ DiagonalOn φ ψ (𝓝 (1,0)) := by
  have ha : (travelling 1).momentum = π := by simp [travelling_charge]
  have hb : (travelling (-1)).momentum = -π := by simp [travelling_charge]
  obtain ⟨φ,ψ,γ,h,_⟩ := develop (ε := 1) (L := 1) (R := 1)
    (by norm_num) zero_lt_one zero_lt_one (travelling_periodic 1) (travelling_periodic (-1))
    (by rw [ha,hb,add_neg_cancel]) m
  exact ⟨ha,hb,φ,ψ,γ,h,travelling_mixed h⟩

#print axioms travelling_periodic
#print axioms travelling_charge
#print axioms travelling_mixed
#print axioms travelling_vacuum

end ADM.Gowdy.Cross.Canonical
