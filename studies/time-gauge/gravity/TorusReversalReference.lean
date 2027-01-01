import TorusReversalDirection
import TorusReferenceMinimax

/-! # The sharp price of orientation on the full Einstein survey -/
noncomputable section
namespace ADM.Quantum.Reversal
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open Osgood Osgood.Pair Osgood.Pair.Survey
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open AntiWick.Infinite (neutral End vacuum vacuum_unit)
open Sample (Hilbert)
open Edge (Parameters angle)
open Real (exp)
variable {s c a x t k h D C ε η : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {n m : ℕ} {i : Site} {y : Hilbert}

open Edge (elapsed duration travel travel_unit)
open Sample (ev)
variable {v : Atlas s (-c)} {B : Set Hilbert} {δ p : ℝ} {F : End}

open Reference (Effect Two Invariant block block_effect block_invariant worst worst_lower
  worst_block_le separation)

variable (U : Universal) (w : Window u a) (w' : Window v a)
  (ρ : TorusQuantum.Width) (hB : IsCompact B) (hu : ∀ y ∈ B, ‖y‖ = 1)

def compass (n : ℕ) := block reversal (direction U n)

theorem compass_ok (n : ℕ) :
    Effect (compass U n) ∧ Invariant J (compass U n) :=
  ⟨block_effect reversal (direction_effect U n),block_invariant reversal _⟩

include w in
/-- Exact optimal worst error for the **actual** two propagated states,
allowing the effect to depend on that pair. -/
theorem pair_minimum (hp : p ∈ Icc (0:ℝ) 1) (hy : ‖y‖ = 1)
    (β : ScaleTT.Frame) (v' : Window v a)
    (h x t : ℝ) :
    let z := travel β ρ w h x y t
    let z' := travel β ρ v' h x (J y) t
    IsLeast {r : ℝ | ∃ G : Two Hilbert →L[ℂ] Two Hilbert, Effect G ∧ Invariant J G ∧
       max (1-Reference.prob p G z) (Reference.prob p G z') = r}
      ((1-p*separation z z')/2) := by
  dsimp only
  rw [travel_reverse β ρ w v']
  exact Reference.minimax reversal hp (travel_unit β ρ w h x t hy)

private theorem calibrated {F : End} (hF : Effect F) {z : Hilbert} (hz : ‖z‖ = 1)
    (ha : 1 - ev z F < δ) (hb : ev (J z) F < δ) (hd : 0 < δ) (hp : p ∈ Icc (0:ℝ) 1) :
    (∀ G : Two Hilbert →L[ℂ] Two Hilbert, Effect G → Invariant J G →
       (1-p)/2 ≤ worst J p G z) ∧
    worst J p (block reversal F) z ≤ (1-p)/2 + δ := by
  refine ⟨fun _ hg hi => worst_lower reversal hp hg hi hz,?_⟩
  have h₁ : 1 - Reference.born z F ≤ δ := ha.le
  have h₂ : Reference.born (J z) F ≤ δ := hb.le
  exact (worst_block_le reversal hp hF hz h₁ h₂).trans (add_le_add le_rfl
    (mul_le_of_le_one_left hd.le (by linarith only [hp.2])))

include w w' hB hu in
theorem uniform_minimax (hk : 0 < scale s c) (hη : 0 < η) (hd : 0 < δ) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ y ∈ B, ∀ β : ScaleTT.Frame, Matched s β →
      ∀ x t : ℝ, |x| ≤ a → |t| ≤ a → η ≤ |t-x| →
        let z := travel β ρ w h x y t
        ∀ p ∈ Icc (0:ℝ) 1,
          (∀ G : Two Hilbert →L[ℂ] Two Hilbert, Effect G → Invariant J G →
             (1-p)/2 ≤ worst J p G z) ∧
          worst J p (compass U (level h)) z ≤ (1-p)/2 + δ := by
  filter_upwards [direction_errors U w w' ρ hB hu hk hη hd]
    with h hh y hy β hβ x t hx ht hxt
  dsimp only
  intro p hp
  have hz := travel_unit β ρ w h x t (hu y hy)
  obtain ⟨ha,hb⟩ := hh y hy β hβ x t hx ht hxt
  unfold compass
  exact calibrated (direction_effect U (Pair.level h)) hz ha hb hd hp

#print axioms compass_ok
#print axioms pair_minimum
#print axioms uniform_minimax

end ADM.Quantum.Reversal
