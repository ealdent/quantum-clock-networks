import SliceRodStripeOrigin

/-! # One invariant meter, as compression of a density-weighted measurement -/
noncomputable section
namespace ADM.Slice.Rod.StripeClock

open Quantum TorusSpace Filter Set
open scoped Topology Real ContDiff
open TorusAtlas (Atlas Gauge Ball Coord weaken frame cutoff project includeFinite)
open TorusAtlas.Clip (Labels Window domain compactSet mem_compactSet compact_subset)
open TorusAtlas.Local (JointAt)
open LatticeCharge (Site)
open NeutralPoint (Equivariant orbit_eval)
open AntiWick.Infinite (neutral)
open AntiWick.Infinite.Packet (Initialized Localized)
open Osgood (Detector)
open Real (exp)
open TorusAtlas

set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1100000
set_option maxRecDepth 4700

variable {s c a T ε H p : ℝ} {u : Atlas s c}
    {d : TorusAtlas.State} {γ : ℝ → TorusAtlas.State} {β : ScaleTT.Frame} {ρ : TorusQuantum.Width}

open Motion.Moving (gain gain_cap observable)
open AntiWick.Infinite.Packet (scaled scaled_bound)
variable {us : Atlas s (-4*H)} (β ρ) (w : Window us a)

/-- The orientation is set by the known branch. No time or trajectory occurs here. -/
def oriented (z : Labels) : ℝ :=
  H * (eval 0 (Xfield β ρ w z) - eval halfTurn (Xfield β ρ w z))

theorem oriented_cont : Continuous (oriented β ρ w) :=
  continuous_const.mul ((X_cont β ρ w 0).sub (X_cont β ρ w halfTurn))

theorem oriented_bound : ∃ C : ℝ, ∀ z, |oriented β ρ w z| ≤ C := by
  obtain ⟨C,hc⟩ := X_bound β ρ w 0
  obtain ⟨D,hd⟩ := X_bound β ρ w halfTurn
  refine ⟨|H| * (C+D),fun z => ?_⟩
  rw [oriented,abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hc z) (hd z))) (abs_nonneg _)

def detector : Detector where
  value := (origin β ρ w).score (oriented β ρ w)
  measurable := ((origin β ρ w).score_cont (oriented_cont β ρ w)).measurable
  cap := (origin β ρ w).price * (oriented_bound β ρ w).choose
  bounded := (origin β ρ w).score_le (oriented_bound β ρ w).choose_spec
  invariant := (origin β ρ w).score_inv (oriented_cont β ρ w)

theorem detector_cont : Continuous (detector β ρ w).value :=
  (origin β ρ w).score_cont (oriented_cont β ρ w)

theorem detector_eq (z : Labels) :
    (detector β ρ w).value z = H * (atOffset β ρ w 0 z - atOffset β ρ w halfTurn z) := by
  let F := fun y => density (κ β ρ w) (Kfield β ρ w y) * (H • gap (Xfield β ρ w y))
  have ht : Equivariant (fun z => gap (Xfield β ρ w z)) := by
    intro j τ y
    exact (congrArg₂ (· - ·) (X_turn β ρ w j τ y)
      (Rod.shifted (X_turn β ρ w) halfTurn j τ y)).trans (translate_sub _ _ _).symm
  have h : Equivariant F := by
    intro j τ y
    exact (congrArg₂ (· * ·) (centered (K_turn β ρ w) (κ β ρ w) j τ y)
      ((congrArg (H • ·) (ht j τ y)).trans (translate_smul _ _ _).symm)).trans
        (translate_mul _ _ _).symm
  have he : (fun y => (origin β ρ w).p y * oriented β ρ w y) = fun y => eval 0 (F y) := by
    funext y
    dsimp only [F]
    rw [map_mul,density_eval,map_smul,smul_eq_mul,gap,map_sub,eval_translate,zero_add]
    rfl
  change (origin β ρ w).score (oriented β ρ w) z = _
  rw [Origin.score,he,orbit_eval h 0 z, relative,relative,translate_zero,← map_sub,← mul_sub]
  dsimp only [F,gap]
  rw [mul_smul_comm,map_smul,smul_eq_mul]

def sensor : Detector := (detector β ρ w).scale (gain (detector β ρ w))

theorem sensor_cap : (sensor β ρ w).cap ≤ 1 := gain_cap _

theorem sensor_cont : Continuous (sensor β ρ w).value :=
  continuous_const.mul (detector_cont β ρ w)

theorem compressed (h : ℝ) :
    compress neutral.subtypeₗᵢ (((origin β ρ w).dilate h).weigh
      (scaled (oriented β ρ w) h)
      ((oriented_cont β ρ w).comp (continuous_const.smul continuous_id))
      (scaled_bound (oriented_bound β ρ w).choose_spec h)) =
    observable (detector β ρ w) h := by
  rw [Origin.reduce]
  ext v : 1
  apply Subtype.ext
  rw [observable,Detector.act,AntiWick.Infinite.physical_apply,AntiWick.Infinite.physical_apply]
  exact DFunLike.congr_fun (Plane.congr_op
    (orbit_scaled (fun z => (origin β ρ w).p z * oriented β ρ w z) h)) v.val

theorem normalize (h : ℝ) :
    observable (sensor β ρ w) h =
      (gain (detector β ρ w) : ℂ) • observable (detector β ρ w) h :=
  Detector.scale_act (gain (detector β ρ w)) ((detector β ρ w).dilate (Real.sqrt h))

#print axioms detector_eq
#print axioms sensor_cont
#print axioms compressed
#print axioms normalize
end ADM.Slice.Rod.StripeClock
