import GowdySingleMeter

/-! # Exact covariance and one-site error in physical Hilbert norm -/
noncomputable section
namespace ADM.Gowdy.Single
open MeasureTheory Weyl Physical Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200

open Real (cos sqrt)
open Beam (size)

def gain (i : ℕ) (a : Pair) (z : Point) :=
  sqrt (size (Label.transfer (Fock.transfer z.1 z.2 i).adj (kick 1 a)))

theorem gain_cont (i : ℕ) (a : Pair) : Continuous (gain i a) := by
  obtain ⟨ha,hb,hc,hd⟩ := transfer_cont i
  unfold gain size Label.transfer Step.adj Step.top Step.bot
  dsimp only
  fun_prop

theorem kick_norm (z : Point) (i : ℕ) (a : Pair) (u : ℝ) :
    sqrt (size (Label.transfer (Fock.transfer z.1 z.2 i).adj (kick u a))) =
      |u| * gain i a z := by
  have h (M : Step) : Label.transfer M (kick u a) =
      Beam.scale u (Label.transfer M (kick 1 a)) := by
    simp only [kick,Label.transfer,Step.top,Step.bot,Beam.scale]
    congr 1 <;> ring
  rw [h,Beam.size_scale,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  rfl

theorem kick_pair (z : Point) (i : ℕ) (a : Pair) (r u θ : ℝ) :
    Label.symp (Label.transfer (Fock.transfer z.1 z.2 i).adj (kick u a))
      (Label.rot θ (axis r)) = u * r * signal i a z * cos θ := by
  rw [Beam.symp_adj]
  simp only [Label.symp, Label.transfer, Label.rot, axis, kick, signal,
    readout, Step.top, Step.bot]
  ring

theorem orbit_bound (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) (z : Point)
    (i : ℕ) (a : Pair) (u θ : ℝ) :
    ‖localMap i a u (insertAt S r z i (orbit r θ)) -
        phase (u*r*signal i a z*cos θ) • P (insertAt S r z i (coherent (axis r)))‖ ≤
      |u| * gain i a z := by
  let L := insertAt S r z i
  let v := Label.transfer (Fock.transfer z.1 z.2 i).adj (kick u a)
  have he : ‖W₂ v (orbit r θ) - phase (u*r*signal i a z*cos θ) • orbit r θ‖ ≤
      |u| * gain i a z := by
    rw [orbit,R_coherent,norm_sub_rev,←kick_pair z i a,←kick_norm z i a]
    exact Real.le_sqrt_of_sq_le ((Beam.weyl_error_sq v _).trans
      (by linarith only [Beam.size_nonneg v]))
  have hL : L (W₂ v (orbit r θ)) = Local i (kick u a) (L (orbit r θ)) := by
    simp only [L,insertAt_apply]
    have hh := Physical.covariant z.1 z.2 i v (slot (rings S r) i (orbit r θ))
    rw [show Label.transfer (Fock.transfer z.1 z.2 i) v = kick u a from
      Beam.transfer_adj _ (Fock.determinant z.1 z.2 i) _,Local,site_slot] at hh
    exact hh
  rw [localMap_apply,← project_orbit S r z i θ, ←hL, ←map_smul,←map_sub]
  refine (fixed.norm_orthogonalProjection_apply_le _).trans ?_
  rw [← L.map_smul,← L.map_sub,show ∀ x, ‖L x‖ = ‖x‖ from insertAt_norm S hr z i]
  exact he

theorem orbit_cos_bound (S : Finset ℕ) {r : ℝ} (hr : 1 ≤ r) (z : Point)
    (i : ℕ) (a : Pair) (u θ : ℝ) :
    ‖window i a u (insertAt S r z i (orbit r θ)) -
      micro (u*r*signal i a z) θ • P (insertAt S r z i (coherent (axis r)))‖ ≤
      |u| * gain i a z / 2 := by
  have hm := orbit_bound S hr z i a (-u) θ
  simp only [neg_mul,abs_neg] at hm
  have hp := orbit_bound S hr z i a u θ
  rw [window,ContinuousLinearMap.smul_apply,ContinuousLinearMap.add_apply,←Complex.coe_smul,
    ← phase_mean, mul_smul,add_smul,← smul_sub,add_sub_add_comm,norm_smul,Complex.norm_real,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le ..).trans (add_le_add hp hm))
    (by norm_num : (0:ℝ) ≤ 1/4)).trans ?_
  exact le_of_eq (by ring)

#print axioms orbit_cos_bound

end ADM.Gowdy.Single
