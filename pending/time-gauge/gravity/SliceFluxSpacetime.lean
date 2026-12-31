import SliceFluxRay

/-! # All-orders smoothness before pulling back to the graph -/
noncomputable section
namespace ADM.Slice.GraphFlux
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
def trig (a : Index → ℝ) (i : Index) (s : ℝ) :=
  a i * Real.cos (s + offset i.2)

theorem trig_smooth (a : Index → ℝ) (i : Index) :
    ContDiff ℝ ∞ (trig a i) :=
  contDiff_const.mul (contDiff_id.add contDiff_const).cos

theorem trig_bound (a : Index → ℝ) (i : Index) (k : ℕ) (x : ℝ) :
    ‖iteratedFDeriv ℝ k (trig a i) x‖ ≤ |a i| := by
  have d : ContDiff ℝ k (fun t : ℝ => Real.cos (t + offset i.2)) :=
    (contDiff_id.add contDiff_const).cos
  unfold trig
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_const_mul d.contDiffAt,
    iteratedDeriv_comp_add_const,Real.norm_eq_abs,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_iteratedDeriv_cos_le_one _ _)

theorem ray_jet (a : Index → ℝ) (i : Index) (k : ℕ) (y : Joint) :
    ‖iteratedFDeriv ℝ k (trig a i ∘ ray i) y‖ ≤ 4^k * (ν i^k * |a i|) := by
  rw [(ray i).iteratedFDeriv_comp_right (i:=k)
    ((trig_smooth a i).of_le (show (k:WithTop ℕ∞) ≤ ∞ from mod_cast le_top (a:=(k:ℕ∞)))) y le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  exact (mul_le_mul (trig_bound a i k _) (pow_le_pow_left₀ (norm_nonneg _)
    (ray_bound i) k) (by positivity) (abs_nonneg _)).trans_eq (by rw [mul_pow]; ring)

theorem spacetime {a : Index → ℝ} (h : Rapid a) :
    ContDiff ℝ ∞ (fun y : Joint => ∑' i, (trig a i ∘ ray i) y) :=
  contDiff_tsum (v := fun k i => 4^k * (ν i^k * |a i|))
    (fun i => (trig_smooth a i).comp (ray i).contDiff)
    (fun k _ => (h k).mul_left _) fun k i x _ => ray_jet a i k x

#print axioms trig_smooth
#print axioms trig_bound
#print axioms ray_jet
#print axioms spacetime

end ADM.Slice.GraphFlux
