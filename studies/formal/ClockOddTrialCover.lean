import Formal.ClockOddTrialContinuity
import Formal.ClockOddTrialFinite

/-!
Compactness extracts a finite schedule from any prescribed set of positive delays accumulating at zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.OddTrial
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open Filter Topology
open scoped Matrix ComplexConjugate
open UnitaryClock (Model)
variable {X : Type} [Fintype X] {U : Mat X} {C : Model U} {x : X → ℂ}
variable {A B J : Type} {data : A × Bool → ClockTrials.Table J} {q : B → J × ℝ} {f : A → X → ℂ}
variable {t δ : ℝ}

open ClockTrials (read)

variable [TopologicalSpace A] [CompactSpace A]

def schedule (s : Finset (Bool × ℝ)) (i : s) := i.val

theorem cover (w : ∀ b t σ, Continuous (fun i => data (i,σ) b t))
    {r : Set ℝ} (p : ∀ i j, ∃ t ∈ r, ∃ b, data (i,true) b t ≠ data (j,false) b t) :
    ∃ s : Finset (J × ℝ), (∀ x ∈ s, x.2 ∈ r) ∧
      ClockTrials.Stable data Prod.snd (fun i : s => i.val) := by
  let E (l : J × r) := {z : A × A | data (z.1,true) l.1 l.2 ≠ data (z.2,false) l.1 l.2}
  have o (l : J × r) : IsOpen (E l) :=
    isOpen_ne_fun ((w _ _ true).comp continuous_fst) ((w _ _ false).comp continuous_snd)
  have c : (Set.univ : Set (A × A)) ⊆ ⋃ l, E l := by
    rintro ⟨i,j⟩ _
    obtain ⟨t,m,b,z⟩ := p i j
    exact Set.mem_iUnion.mpr ⟨(b,⟨t,m⟩),z⟩
  obtain ⟨u,h⟩ := isCompact_univ.elim_finite_subcover E o c
  let g (l : J × r) := (l.1,l.2.val)
  refine ⟨u.image g,?_,compact (fun l σ => w l.val.1 l.val.2 σ) ?_⟩
  · intro x y
    obtain ⟨l,_,rfl⟩ := mem_image.mp y
    exact l.2.property
  intro i j
  obtain ⟨l,m,a⟩ := Set.mem_iUnion₂.mp (h (Set.mem_univ (i,j)))
  exact ⟨⟨g l,mem_image_of_mem g m⟩,a⟩

theorem menu (C : Model U) (e : Normal f) (g : Continuous f) {r : Set ℝ}
    (p : ∃ᶠ t in 𝓝[>] (0:ℝ), t ∈ r) :
    NoFlip C f ↔ ∃ s : Finset (Bool × ℝ), (∀ x ∈ s, x.2 ∈ r) ∧
      ClockTrials.Stable (response C f) Prod.snd (schedule s) := by
  constructor
  · intro h
    apply cover (data := response C f) (r := r) (fun b t σ => (meter C σ b t).comp g)
    intro i j
    obtain ⟨t,m,d⟩ := (p.and_eventually (OddProbe.opposite C (e i) (e j))).exists
    exact ⟨t,m,separates (mt d.mp (h i j))⟩
  rintro ⟨s,_,a⟩
  exact necessary e (ClockTrials.stable (valid C e) a).better

end ClockNetwork.OddTrial
