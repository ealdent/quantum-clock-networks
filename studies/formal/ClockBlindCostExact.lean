import Formal.ClockBlindCostFinite

/-!
Unknown common spacing doubles the exact cost of each change from two extra ports to four. The allowed set of spacings need only contain a positive interval abutting zero.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.BlindCost
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection RayFrame
open BlindFrame (oddPart plane localEntry rotated charge mid antisym)
open PortPoly (Lab Wins amplitude)
open LagMoment (Terms)
open PortRead (gain)
open scoped Matrix ComplexConjugate Real
variable {I : Type} [Fintype I] {i j k l n m a b : ℕ} {p q t u : ℝ}
variable {f g : ℝ → ℝ → ℝ} {F G : ℝ → ℝ → ℂ} {c z : ℂ} {x y : Lab}
variable {s w : Fin 3}
variable {d : I → Fin 3} {U V : I → Lab} {B : Finset I}
variable {R : Mat (I → Lab)} {M : Operator (I → Lab)}
open BlindStep (Reads Physical)
open PortCut (Ordered changes candidates)
open LagMoment (Scheme Keys gap)
variable {S T : Set ℝ}

def Feasible (S : Set ℝ) (n : ℕ) :=
  PortSet.Separated S ∧ 3 ≤ n ∧ PortSet.Bound S ((n-3)/4)

def Short (T : Set ℝ) :=
  T ⊆ Set.Ioo (0:ℝ) π ∧ ∃ t ∈ Set.Ioo (0:ℝ) π, Set.Ioc (0:ℝ) t ⊆ T

theorem short : Short (Set.Ioo (0:ℝ) π) :=
  ⟨Set.Subset.refl _,π/2,⟨by positivity,by linarith [Real.pi_pos]⟩,
    fun _ h => ⟨h.1,h.2.trans_lt (by linarith [Real.pi_pos])⟩⟩

theorem criterion (s : S ⊆ Set.Icc (0:ℝ) 1) (e : S.Nonempty)
    (h : Short T) (n : ℕ) :
    (Reads S T n ↔ Feasible S n) ∧ (Physical S T n ↔ Feasible S n) := by
  have g : Reads S T n → Feasible S n := by
    intro r
    obtain ⟨t,b,k⟩ := h.2
    have v := k (show t ∈ Set.Ioc (0:ℝ) t from ⟨b.1,le_rfl⟩)
    refine ⟨PortSet.necessary s (PortRead.lower s (BlindStep.fixed r v)),three s e r v,?_⟩
    intro x l d a
    have u := lower d a r b k
    omega
  have w : Feasible S n → Physical S T n := by
    rintro ⟨d,p,c⟩
    exact BlindStep.upper h.1 d e c (by omega)
  exact ⟨⟨g,fun u => BlindStep.forget (w u)⟩,⟨fun r => g (BlindStep.forget r),w⟩⟩

variable {x₀ : ℝ} {xs : List ℝ}

theorem sufficient (d : Ordered (x₀::xs)) (v : T ⊆ Set.Ioo (0:ℝ) π)
    (g : 4*changes x₀ xs+3 ≤ n) : Physical (candidates (x₀::xs)) T n := by
  have q := (PortCut.sign_count d _).mpr le_rfl
  obtain ⟨P,w,j⟩ := q
  exact BlindStep.implement v (fun _ a => PortCut.inside (d.1 _ a)) ⟨P,w.raise (by omega),j⟩ g

theorem count (d : Ordered (x₀::xs)) (h : Short T) (n : ℕ) :
    (Reads (candidates (x₀::xs)) T n ↔ 4*changes x₀ xs+3 ≤ n) ∧
    (Physical (candidates (x₀::xs)) T n ↔ 4*changes x₀ xs+3 ≤ n) := by
  obtain ⟨t,b,k⟩ := h.2
  have u := lower (t:=t) (S:=candidates (x₀::xs)) (n:=n) d (Set.Subset.refl _) (T:=T)
  exact ⟨⟨fun r => u r b k,fun g => BlindStep.forget (sufficient d h.1 g)⟩,
    ⟨fun r => u (BlindStep.forget r) b k,sufficient d h.1⟩⟩

theorem quartet (n : ℕ) :
    (Reads (candidates [1/10,4/5,3/10,3/5]) (Set.Ioo (0:ℝ) π) n ↔ 15 ≤ n) ∧
    (Physical (candidates [1/10,4/5,3/10,3/5]) (Set.Ioo (0:ℝ) π) n ↔ 15 ≤ n) := by
  have d : Ordered [1/10,4/5,3/10,3/5] := by
    norm_num [PortCut.Ordered,PortCut.Active,PortCut.minor,min_def,List.pairwise_cons]
  have r := count d short n
  norm_num [PortCut.changes,PortCut.side] at r
  exact r

end ClockNetwork.BlindCost
