import TorusStaticPropagation
import TorusOrbitFlowProducts

/-! # Loss of time resolution at fixed macroscopic resolution -/
noncomputable section
namespace ADM.Quantum.Osgood.Static
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler LatticeLift LatticeReduced
open LatticeChart (Complement Mcost scalarEq vectorEq shifted)
open LatticeAtlas (Free)
open TorusModuli (Hom uniform)
open TorusAtlas (Atlas Ball Coord frame frame_free line)
open TorusAtlas.Clip (Window domain domain_iff)
open EinsteinKinetic (MatJet)
open Real (exp)
variable {s c a r : ℝ} {u : Atlas s c} {e : Hom} {x p : Coord}

open AntiWick.Infinite (neutral)
open AntiWick.Infinite.Packet (Localized)
variable {T : ℝ} {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {ψ : ℝ → ↥neutral}

/-- A fixed finite sequence of continuous invariant macroscopic tests.
The times can depend arbitrarily on the resolution parameter and on each other. -/
theorem no_contrast (m : Margin u a e) (he : ‖e‖ ≤ 1/768000)
    (ht : 0 ≤ T) (ht' : T ≤ a/2) (hp : Localized (staticLabel β ρ e) ψ)
    {ι : Type} (l : List (Query T ι)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ i j : ι,
      ‖(l.map (Query.op β ρ m.window h i)).prod (ψ h) -
       (l.map (Query.op β ρ m.window h j)).prod (ψ h)‖ < ε := by
  obtain ⟨F,_,hF⟩ := propagation β ρ m he ht ht'
  filter_upwards [(hF ψ hp).products l (ε/2) (half_pos hε)] with h hh i j
  let b := (l.map (Query.value (fun _ => staticLabel β ρ e) i)).prod • ψ h
  refine (norm_sub_le_norm_sub_add_norm_sub _ b _).trans_lt ?_
  rw [norm_sub_rev b]
  exact (add_lt_add (hh i) (hh j)).trans_eq (add_halves ε)

#print axioms no_contrast

end ADM.Quantum.Osgood.Static
