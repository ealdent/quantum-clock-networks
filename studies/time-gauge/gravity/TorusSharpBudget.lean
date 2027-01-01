import TorusSharpBand

/-! # Which quantifier fails for bounded observations of the interacting evolution -/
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

open AntiWick.Infinite.Packet.Cost (Within)

def BandAll (ha : 0 < a) (ρ : TorusQuantum.Width) (T : ℝ) (γ : ℝ → Input)
    (b : ℝ → ℕ) (X : State) :=
  ∀ i : Fin 5,
    Band T (fun _ hh => sensorQ ha ρ hh i) (fun h => resolution a (positionScale ρ h))
      b X (fun t => (γ t).2.1.1 i) ∧
    Band T (fun _ hh => sensorP ha ρ hh i) (fun h => resolution a (momentumScale ρ h))
      b X (fun t => (γ t).2.2.1 i)

theorem band_bound (ha : 0 < a) (ρ : TorusQuantum.Width) (b : ℝ → ℕ) :
    ∃ B : ℝ → ℝ, ∀ h, ∀ hh : 0 < h, ∀ i : Fin 5, ∀ j ≤ b h,
      ‖sensorQ ha ρ hh i (resolution a (positionScale ρ h)+j)‖ ≤ B h ∧
      ‖sensorP ha ρ hh i (resolution a (momentumScale ρ h)+j)‖ ≤ B h := by
  have aux (h : ℝ) (hh : 0 < h) := Finite.bddAbove_range
    (fun y : Fin 5 × Fin (b h+1) =>
      max ‖sensorQ ha ρ hh y.1 (resolution a (positionScale ρ h)+y.2.val)‖
        ‖sensorP ha ρ hh y.1 (resolution a (momentumScale ρ h)+y.2.val)‖)
  unfold BddAbove at aux
  choose! B hb using aux
  refine ⟨B,fun h hh i j hj => max_le_iff.mp ?_⟩
  exact hb h hh ⟨(i,⟨j,Nat.lt_succ_of_le hj⟩),rfl⟩

/-- No finite resolution budget chosen in advance certifies the sharp result.
The perturbation can depend on the entire budget and on the desired lower bound. -/
theorem no_finite_budget (q : Segment u a T ε γ) (hc : Corresponds w T ε γ)
    (hi : Initialized (label β ρ γ 0) ψ) (b : ℝ → ℕ) (R : ℝ → ℝ) :
    ∃ z : ℝ → D, let φ := fun h => j (z h)
      Localized (label β ρ γ 0) φ ∧
      (∀ C, Within ψ C → Within φ C) ∧
      (∀ h > 0, WaveLe (φ h) (ψ h) ∧ ∀ t,
        ‖packetState β ρ w φ h t - packetState β ρ w ψ h t‖ ≤ h) ∧
      BandAll w.pos ρ T γ b (packetState β ρ w φ) ∧
      Unresolved T ρ R (packetState β ρ w φ) := by
  obtain ⟨B,hB⟩ := band_bound w.pos ρ b
  obtain ⟨z,hz,he,hr⟩ := escape_devices β ρ w hi.localized T R B
  refine ⟨z,hz,fun _ => within_of_waveLe (fun h hh => (he h hh).1),
    fun h hh => ⟨(he h hh).1,fun t => ((he h hh).2 t).1⟩,?_,hr⟩
  obtain ⟨_,_,hp⟩ := hc β ρ
  have hd := ((refined_iff q w.pos (hp ψ hi.localized).1).mp (sharp_tracks q hc hi)).2
  intro i
  constructor
  · refine ((hd i).1.band b).close (a:=a) ?_ (fun h hh j hj t =>
      ⟨((he h hh).2 t).1,((he h hh).2 t).2 _ (hB h hh i j hj).1⟩)
    intro t ht
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans
      ((norm_fst_le (γ t).2.1).trans ((norm_fst_le (γ t).2).trans (q.small t ht)))
  · refine ((hd i).2.band b).close (a:=a) ?_ (fun h hh j hj t =>
      ⟨((he h hh).2 t).1,((he h hh).2 t).2 _ (hB h hh i j hj).2⟩)
    intro t ht
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ i).trans
      ((norm_fst_le (γ t).2.2).trans ((norm_snd_le (γ t).2).trans (q.small t ht)))
#print axioms band_bound
#print axioms no_finite_budget

end ADM.Quantum.Sharp.Free
