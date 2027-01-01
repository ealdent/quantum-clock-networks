import TorusSharpSchedules

/-! # Exactly which uniform finite readings recover all the sharp errors -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open Osgood (axis TimeContinuous measureOp clockK clock_regular atPlanck packetState)
open Motion (Input label)
open Motion.Moving (Segment)
open TorusUnitary (Path)
variable {c s T ε t : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a}
  {x y : ↥neutral}

open AntiWick.Infinite.Packet (Localized Initialized)
open Motion.Moving (Corresponds)
open Osgood (UniformZero Propagates)
variable {ψ : ℝ → ↥neutral} {γ : ℝ → Input} {F : ℝ → Detector}

variable {X : State}

def Refined (ha : 0 < a) (ρ : TorusQuantum.Width) (T : ℝ) (γ : ℝ → Input) (X : State) :=
  ∀ i : Fin 5,
    Every T (fun _ hh => sensorQ ha ρ hh i) (fun h => resolution a (positionScale ρ h))
      X (fun t => (γ t).2.1.1 i) ∧
    Every T (fun _ hh => sensorP ha ρ hh i) (fun h => resolution a (momentumScale ρ h))
      X (fun t => (γ t).2.2.1 i)

/-- Membership for every h>0 and every t is separate from h→0 estimates. -/
def OnGraph (ρ : TorusQuantum.Width) (X : State) :=
  ∀ i : Fin 5, (∃ y, Along (fun _ => Q i) (qScale ρ) X y) ∧
    (∃ y, Along (fun h => P h i) (pScale ρ) X y)

theorem size_le {y k : ℝ} (hk : 0 < k) (hy : |y| ≤ a/4) {n : ℕ}
    (hn : resolution a k ≤ n) : |y| ≤ k/2*(n:ℝ) :=
  (hy.trans (resolution_le a hk)).trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (half_pos hk).le)

theorem refined_iff (q : Segment u a T ε γ) (ha : 0 < a)
    (hx : ∀ h > 0, ∀ t, ‖X h t‖ = 1) :
    SharpTracks T γ ρ X ↔ OnGraph ρ X ∧ Refined ha ρ T γ X := by
  constructor
  · intro hs
    refine ⟨fun i => ?_,fun i => ?_⟩
    · obtain ⟨⟨y,hy,_⟩,⟨z,hz,_⟩⟩ := hs i
      exact ⟨⟨y,hy⟩,⟨z,hz⟩⟩
    obtain ⟨⟨y,hy,cy⟩,⟨z,hz,cz⟩⟩ := hs i
    constructor
    · refine every_of_finite cy hx (kq_zero ρ) (fun _ hh => scale_pos ρ hh) ?_
      intro h hh t ht n hn
      refine finite_Q ha ρ hh i (hy h hh t) n (size_le (scale_pos ρ hh) ?_ hn)
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ i).trans
        ((norm_fst_le (γ t).2.1).trans ((norm_fst_le (γ t).2).trans (q.small t ht)))
    · refine every_of_finite cz hx (kp_zero ρ) (fun _ hh => momentum_pos ρ hh) ?_
      intro h hh t ht n hn
      refine finite_P ha ρ hh i (hz h hh t) n (size_le (momentum_pos ρ hh) ?_ hn)
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ i).trans
        ((norm_fst_le (γ t).2.2).trans ((norm_snd_le (γ t).2).trans (q.small t ht)))
  · rintro ⟨hg,hr⟩ i
    obtain ⟨⟨y,hy⟩,⟨z,hz⟩⟩ := hg i
    exact ⟨⟨y,hy,(hr i).1.concentrates fun h hh t =>
      ((recover_Q ha ρ hh i).limit _ _).mp (hy h hh t)⟩,
      ⟨z,hz,(hr i).2.concentrates fun h hh t =>
      ((recover_P ha ρ hh i).limit _ _).mp (hz h hh t)⟩⟩
#print axioms size_le
#print axioms refined_iff

end ADM.Quantum.Sharp.Free
