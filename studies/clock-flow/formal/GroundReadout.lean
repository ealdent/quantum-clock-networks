import ClockFlow.GroundRank
import ClockFlow.GroundRecovery

/-! Decode directly from a stationary projection, a factorization
and a ray. Completeness follows from a test on the projection alone. -/
noncomputable section
namespace ClockFlow.GroundRelation
open Matrix Finset Meter Flux
variable {I L : Type*} [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]

def accepted (G : Obs (L × I)) (v : L → ℂ) :=
  legal G ∧ trace G = size I ∧ bracket v v = 1 ∧
  (port I v)ᴴ * G * port I v = (1/2:ℂ) • (1 : Obs I)

theorem readout_iff {G : Obs (L × I)} {v : L → ℂ} (g : legal G) (u : bracket v v=1) :
    accepted G v ↔ ∃! Y, Images (port I v) Y ∧ plane (port I v) Y = G := by
  rw [← criterion g,rank_test g (port_unit u)]
  exact ⟨fun h => ⟨h.2.1,h.2.2.2⟩,fun h => ⟨g,h.1,u,h.2⟩⟩

omit [DecidableEq I] [DecidableEq L] in
theorem all_rows (Y : Matrix (L × I) I ℂ) :
    ∑ l, (fibre Y l)ᴴ * fibre Y l = Yᴴ * Y := by
  ext i j : 1
  simp [fibre,Matrix.sum_apply,Matrix.mul_apply,Fintype.sum_prod_type]

theorem readout_channel {G : Obs (L × I)} {v : L → ℂ} (h : accepted G v) :
    Complete (fibre (partner G (port I v))) := by
  have b := (rank_test h.1 (port_unit h.2.2.1)).mpr ⟨h.2.1,h.2.2.2⟩
  unfold Complete
  rw [all_rows,(partner_iso h.1 b).right]

omit [DecidableEq L] in
theorem valid_maximum [Nonempty I] {K : L → Obs I} (h : Complete K)
    {v : Option (Bool × L) → ℂ} (m : Maximum (code (lifted K)) v) :
    accepted (code (lifted K)) v := by
  have e := images (lifted_complete h)
  have k := wins_only (lifted_complete h) (marked K) (many h) m
  refine ⟨plane_legal e,plane_rank e,m.1,?_⟩
  have a := phase_unit m.1 k
  rw [k,anchor_phase,conjTranspose_smul,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,← starRingEnd_apply,mul_comm,a,one_smul]
  exact (balanced e).2.1

end ClockFlow.GroundRelation
