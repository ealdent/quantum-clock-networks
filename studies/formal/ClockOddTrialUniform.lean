import Formal.ClockOddTrialLimits
import Formal.ClockOddTrialCover

/-!
Uniform advantage with any bounded adaptive budget is equivalent to arbitrary confidence using a finite menu of nonadaptive triple probes. The obstruction must include limits of the catalogue.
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

def Uniform (data : A × Bool → ClockTrials.Table J) :=
  ∃ (k : ℕ) (F : ClockTrials.Law J Bool) (u : ℝ), 1/2 < u ∧ ClockTrials.Tree k F ∧
    ∀ z, u ≤ F (data z) z.2

def Robust (C : Model U) (f : A → X → ℂ) :=
  NoFlip C (fun i : limits f => i.val)

theorem excludes (e : Normal f) (h : Uniform (response C f)) : Robust C f := by
  obtain ⟨k,F,u,d,w,z⟩ := h
  exact necessary (normed e) ⟨ClockTrials.fixed w,fun i => ⟨0,d.trans_le (extends_bound w z i)⟩⟩

theorem sufficient (e : Normal f) (h : Robust C f) {r : Set ℝ}
    (p : ∃ᶠ t in 𝓝[>] (0:ℝ), t ∈ r) :
    ∃ s : Finset (Bool × ℝ), (∀ x ∈ s, x.2 ∈ r) ∧
      ClockTrials.Stable (response C f) Prod.snd (schedule s) := by
  letI : CompactSpace (limits f) := isCompact_iff_compactSpace.mp (bounded e)
  obtain ⟨s,w,D,δ,d,g⟩ := (menu C (normed e) continuous_subtype_val p).mp h
  refine ⟨s,w,D,δ,d,?_⟩
  rintro ⟨i,b⟩
  exact g (⟨f i,subset_closure (Set.mem_range_self _)⟩,b)

theorem bounded_trial [Fintype B] (h : ClockTrials.Reliable data Prod.snd q) :
    Uniform data := by
  obtain ⟨D,d⟩ := h
  obtain ⟨n,_,w⟩ := d (1/4) (by norm_num)
  exact ⟨_,_,_,by norm_num,ClockTrials.budget q D n,w⟩

theorem schedule_iff (C : Model U) (e : Normal f) {r : Set ℝ}
    (p : ∃ᶠ t in 𝓝[>] (0:ℝ), t ∈ r) :
    Robust C f ↔ ∃ s : Finset (Bool × ℝ), (∀ x ∈ s, x.2 ∈ r) ∧
      ClockTrials.Reliable (response C f) Prod.snd (schedule s) := by
  constructor
  · intro h
    obtain ⟨s,w,z⟩ := sufficient e h p
    exact ⟨s,w,ClockTrials.stable (valid C e) z⟩
  rintro ⟨_,_,d⟩
  exact excludes e (bounded_trial d)

theorem classification (C : Model U) (e : Normal f) :
    Uniform (response C f) ↔ Robust C f := by
  refine ⟨excludes e,fun h => ?_⟩
  obtain ⟨_,_,d⟩ := (schedule_iff C e (r := Set.univ)
    (Eventually.frequently (Eventually.of_forall fun _ => trivial))).mp h
  exact bounded_trial d

end ClockNetwork.OddTrial
