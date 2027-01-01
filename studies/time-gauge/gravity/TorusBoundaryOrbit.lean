import TorusBoundaryEndpoint
import TorusSaturation
import TorusClipPlane

/-! # Rotate a single standing pair through a half circle -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (third third_cont inject inject_derivative inject_origin third_of_force)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable {S : Finset Site}

open Saturation (profile profile_mem)
open Function (update)

def orbitAxis (k : Site) (θ : ℝ) (i : Site) : Plane :=
  if i = k then spin θ axis else axis

theorem orbit_unit (k : Site) (θ : ℝ) (i : Site) : sqLength (orbitAxis k θ i) = 1 := by
  unfold orbitAxis
  split
  · rw [spin_length]
    simp [sqLength,axis]
  · simp [sqLength,axis]

theorem orbit_cont (k : Site) : Continuous (orbitAxis k) := by
  refine continuous_pi fun i => continuous_pi fun b => ?_
  by_cases e : i = k
  · subst i
    fin_cases b <;> simp [orbitAxis,spin,axis] <;> fun_prop
  · simp [orbitAxis,e]; exact continuous_const

theorem orbit_zero (k : Site) : orbitAxis k 0 = fun _ => axis := by
  funext i b
  by_cases e : i = k
  · subst i
    fin_cases b <;> simp [orbitAxis,spin,axis]
  · simp [orbitAxis,e]

theorem orbit_pi (k i : Site) : orbitAxis k Real.pi i = if i = k then -axis else axis := by
  by_cases e : i = k
  · subst i
    funext b
    fin_cases b <;> simp [orbitAxis,spin,axis]
  · simp [orbitAxis,e]

theorem end_flat (ha : 0 < a) (k : Site) (U V : Site → ℝ)
    (hk : V k = -U k) (he : ∀ i, i ≠ k → V i = U i) :
    bound ha (fun _ => a/2,fun i => (a/2 * U i) • orbitAxis k Real.pi i) = flat ha V := by
  unfold flat
  refine congrArg (bound ha) (Prod.ext rfl (funext fun i => ?_))
  dsimp only
  rw [orbit_pi]
  by_cases e : i = k
  · subst i
    simp [hk]
  · simp [he i e,e]

theorem half_turn (ha : 0 < a) {i j k : Site} (hik : i ≠ k) (hjk : j ≠ k)
    (x y z v : ℝ) :
    profile ha (oneAt k z) (threeAt i j k x y 1) (orbitAxis k Real.pi) v =
      endpoint ha i j k (-1) v x y (-z) := by
  refine Prod.ext rfl (Prod.ext (end_flat ha k _ _ ?_ ?_) (end_flat ha k _ _ ?_ ?_))
  · simp [oneAt]
  · intro l hl; simp [oneAt,hl]
  · simp [threeAt,oneAt,hik.symm,hjk.symm]
  · intro l hl
    by_cases e : l = i
    · subst l; simp [threeAt]
    by_cases f : l = j
    · subst l; simp [threeAt,e]
    simp [threeAt,e,f,oneAt,hl]

#print axioms orbit_unit
#print axioms orbit_cont
#print axioms orbit_zero
#print axioms half_turn

end ADM.Quantum.TorusAtlas.Clip.Boundary
