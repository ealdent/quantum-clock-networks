import TorusCanonicalWordRestore
/-! # Uniform decision and restoration of the incoming physical state -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index probeFactor)
open ADM.Slice.GraphFlux.ProperNormal.Horizon
open ADM.Slice.Pointer (Ports Gate)
open ADM.Slice.Block (join)
open Fock.Lift (Reserve)
open Pair.Sample (IsPOVM ev)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C h : ℝ} {P : Apparatus ρ w D}
  {N : ℝ → ℕ} {n m : ℕ} {b : Trial} {α : ℝ} {β : ScaleTT.Frame}
  {l v : Word}


variable {d : Bool} {ζ : ℂ} {W : Built P h n b}
  {t : Reading a} {x : Fock.Space} {y : ↥neutral}

/-- Probability is recorded at the plus port. For loops the full output,
    with the qubit still attached, is close to a product. -/
structure Verdict (W : Built P h n b) (l v : Word) (α : ℝ)
    (d : Bool) (ζ : ℂ) (y : ↥neutral) (ε : ℝ) : Prop where
  law : |ev y (effect W l v α 0) - (if d then 1 else 0)| < ε
  reset : Loop l → Loop v →
    ‖circuit W l v α (join y 0) - mark d (ζ • y)‖ < ε

theorem phase_exists (he : Exact b l v α d) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ (Loop l → Loop v → Returns b l v α d ζ) := by
  by_cases h : Loop l ∧ Loop v
  · obtain ⟨ζ,hz,hr⟩ := reverses h.1 h.2 he
    exact ⟨ζ,hz,fun _ _ => hr⟩
  exact ⟨1,norm_one,fun hl hv => False.elim (h ⟨hl,hv⟩)⟩

theorem verdict (hg : Agrees W l v α β t x y (ε/2)) (hx : ‖x‖ = 1)
    (hy : ‖y - P.initial h x‖ ≤ h) (he : Exact b l v α d)
    (hz : ‖ζ‖ = 1) (hr : Loop l → Loop v → Returns b l v α d ζ)
    (hε : 0 < ε) (hh : h < ε/2) :
    Verdict W l v α d ζ (arrived ρ w h β t y) ε := by
  refine ⟨(hg.prob hx he).trans (half_lt_self hε),fun hl hv => ?_⟩
  exact (hg.restore (hr hl hv) hz).trans
    ((add_lt_add_of_le_of_lt le_rfl (hy.trans_lt hh)).trans_eq (add_halves _))

/-- One finite preparation list suffices for every path pair and phase
    within the budgets, and for all settings in a finite submenu. -/
theorem finite_menu {ι : Type} {q : ι → Trial}
    (hc : ∀ i, Calibrated P N (q i)) (L : Finset ι) (hK : IsCompact K)
    (m : ℕ) (C : ℝ) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0,
    (∀ i : ι, Nonempty (Built P h (N h) (q i))) ∧
    ∃ Y : Finset ↥neutral, (∀ y ∈ Y, y ∈ TorusAtlas.Clip.Boundary.particles ∧ ‖y‖ = 1) ∧
      ∀ x ∈ K, ‖x‖ = 1 → ∃ y ∈ Y, ‖y - P.initial h x‖ ≤ h ∧
        ∀ i ∈ L, ∀ W : Built P h (N h) (q i), ∀ β, Pair.Matched s β →
          ∀ t : Reading a, ∀ l v : Word, l.length ≤ m → v.length ≤ m →
            peak l ≤ C → peak v ≤ C → ∀ α : ℝ, Agrees W l v α β t x y ε := by
  filter_upwards [self_mem_nhdsWithin,(eventually_all_finset L).mpr
    fun i _ => joint (hc i) hK m C he] with h hh hs
  have hp : 0 < h := hh
  obtain ⟨Y,hY,hy⟩ := book P hp hK
  refine ⟨fun i => built P hp _ _,Y,hY,?_⟩
  intro x hx hu
  obtain ⟨y,h₁,h₂⟩ := hy x hx hu
  exact ⟨y,h₁,h₂,fun i hi W β hm t => hs i hi W β hm t x hx hu y (hY _ h₁).2 h₂⟩

#print axioms phase_exists
#print axioms verdict
#print axioms finite_menu

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
