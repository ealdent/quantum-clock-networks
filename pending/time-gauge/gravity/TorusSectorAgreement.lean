import TorusSectorNorm

/-! # The exact null ideal for supported observations -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Sector
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace
open MeasureTheory Charge
open TorusAtlas.Clip.Defect (Escaped limitFilter Concentrated large_sections small_h)
open TorusQuantum (Mode)
variable {K : Set Labels} {ψ : ℝ → ↥neutral} {x : ↥neutral} {h C B : ℝ}

variable (F G : Test)

def Test.diff : Test where
  f z := F.f z - G.f z
  cont := F.cont.sub G.cont
  bounded := ⟨_,fun z => (abs_sub _ _).trans
    (add_le_add (F.bounded.choose_spec z) (G.bounded.choose_spec z))⟩
  inv j v z := by dsimp only; rw [F.inv j v z,G.inv j v z]

theorem Test.op_diff (h : ℝ) : (F.diff G).op h = F.op h - G.op h := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact (congrArg (fun A : Space →L[ℂ] Space => A x.val)
    (operator_sub (scaled F.f h) (scaled_measurable F.cont.measurable h)
      (scaled_bound F.bounded.choose_spec h) (scaled G.f h) (scaled_measurable G.cont.measurable h)
      (scaled_bound G.bounded.choose_spec h)
      (scaled_bound (F.diff G).bounded.choose_spec h))).symm

theorem agreement :
    EqOn F.f G.f K ↔
    ∀ ψ : ℝ → ↥neutral, Supported K ψ →
      Tendsto (fun h => ‖F.op h (ψ h) - G.op h (ψ h)‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have he : EqOn F.f G.f K ↔ ∀ z ∈ K, |(F.diff G).f z| ≤ 0 := by
    simp [EqOn,Test.diff,sub_eq_zero]
  rw [he,exact_bound _ le_rfl]
  simp only [Test.op_diff,ContinuousLinearMap.sub_apply]
  constructor
  · intro hf ψ hp
    refine tendsto_order.2 ⟨fun r hr => Eventually.of_forall fun h =>
      hr.trans_le (norm_nonneg _),hf ψ hp⟩
  intro ht ψ hp r hr
  exact (ht ψ hp).eventually (gt_mem_nhds hr)

#print axioms Test.op_diff
#print axioms agreement

end ADM.Quantum.AntiWick.Infinite.Packet.Sector
