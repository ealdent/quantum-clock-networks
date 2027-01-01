import TorusClipSection
import TorusClipCharge
import TorusClipRotate

/-! # The infinite clipped Hamiltonian is exactly translation invariant -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

open AntiWick (Invariant turn)
open AntiWick.Infinite (embed component)
open TorusQuantum (decode action)

theorem turned (ha : 0 < a) (S : Finset Site) (r : ℝ) (j : I) (τ : ℝ) (z : Labels) :
    project S (data b ρ ha b.unit r (turn (AntiWick.Infinite.component j) τ z)) =
      action (τ • axis j) (project S (data b ρ ha b.unit r z)) := by
  have e : (r, (turn (AntiWick.Infinite.component j) τ z) ∘ embed S) =
      Bargmann.twist (Bargmann.phase (TorusQuantum.component j) τ) (r,z ∘ embed S) := by
    refine Prod.ext rfl (funext fun k => ?_)
    simp only [Function.comp_apply,turn,Bargmann.twist,Bargmann.phase,
      AntiWick.Infinite.component_embed]
  rw [projection,projection,e,TorusQuantum.decode_twist,restrict_action]

variable (ha : Window u a) {r : ℝ}

theorem section_invariant (hr : |r-s| ≤ a) (S : Finset Site) (j : I) :
    Invariant (AntiWick.Infinite.component j) (part b ρ ha S b.unit r) := by
  intro τ z
  exact translation_proj (τ • axis j) (ha.inside _ (data_mem b ρ ha.pos hr _ _))
    (ha.inside _ (data_mem b ρ ha.pos hr _ _)) (turned b ρ ha.pos S r j τ z)

theorem invariant (hr : |r-s| ≤ a) (j : I) :
    Invariant (AntiWick.Infinite.component j) (symbol b ρ ha b.unit r) := by
  intro τ z
  refine tendsto_nhds_unique (section_point b ρ ha hr _ _) ?_
  exact (section_point b ρ ha hr b.unit z).congr fun S =>
    (section_invariant b ρ ha hr S j τ z).symm

#print axioms section_invariant
#print axioms invariant

end ADM.Quantum.TorusAtlas.Clip
