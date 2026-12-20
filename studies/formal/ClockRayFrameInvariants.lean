import Formal.ClockRayFrameSeparate

/-!
A transposition recovers the squared pair overlap. Word equality over permutations therefore needs no separate pair or connectivity assumption.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {c : Y → ℂ}
variable {s : Finset Y} {i j : Y}

theorem transposition (u : Normal f) (i j : Y) :
    loopValue (Equiv.swap i j) f = (Complex.normSq (dot (f i) (f j)):ℂ) := by
  by_cases e : i = j
  · subst j
    simp [loopValue,u _]
  rw [loopValue,← prod_subset (subset_univ {i,j})]
  · rw [prod_pair e,Equiv.swap_apply_left,Equiv.swap_apply_right,
      Complex.normSq_eq_conj_mul_self,dual]
  intro k _ b
  simp at b
  rw [Equiv.swap_apply_of_ne_of_ne b.1 b.2,u k]

theorem invariant (p : BasisChange U) (t : Equiv.Perm Y) (f : Y → X → ℂ) :
    loopValue t (fun i => U *ᵥ f i) = loopValue t f :=
  prod_congr rfl fun _ _ => preserve p _ _

theorem phases (u : Normal f) (v : Normal g) (h : ∀ t, loopValue t f = loopValue t g) :
    ∃ c, Compatible f g c := by
  refine compatible u v ?_ h
  intro i j
  apply Complex.ofReal_injective
  rw [← transposition u,← transposition v,h]

theorem products (p : Compatible f g c) (t : Equiv.Perm Y) :
    loopValue t f = loopValue t g := by
  have e : ∏ i, conj (c (t i)) = ∏ i, conj (c i) :=
    Equiv.prod_comp t (fun i => conj (c i))
  simp only [loopValue,p.2,prod_mul_distrib,e]
  rw [← prod_mul_distrib]
  have h (i) : conj (c i) * c i = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,p.1,Complex.ofReal_one]
  simp [h]

theorem characterization (u : Normal f) (v : Normal g) :
    (∃ c, Compatible f g c) ↔ ∀ t, loopValue t f = loopValue t g :=
  ⟨fun ⟨_,p⟩ => products p,phases u v⟩

end ClockNetwork.RayFrame
