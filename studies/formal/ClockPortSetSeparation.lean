import Formal.ClockPortCutResult

/-!
A point may avoid every mirror in the set and still coincide with a mirror limit. Strict advantage excludes even that possibility.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.PortSet
open Readout Resonance Register Offset Apparatus Grouped

open PortPoly (Witness skew overlap quadratic)
open PortRead (Joint Reads Margin JointMargin SignTest)
open scoped Real
open Polynomial
variable {P : ℝ[X]} {m n : ℕ} {S : Set ℝ} {x y t : ℝ} {s : Finset ℝ}
variable {l : List ℝ}
open PortCut (minor side Active Ordered changes candidates)
variable {T : Set ℝ} {k : ℕ} {z : ℝ}

def Separated (S : Set ℝ) :=
  ∀ x ∈ S, 0 < x ∧ x < 1 ∧ 1-x ∉ closure S

def Bound (S : Set ℝ) (k : ℕ) :=
  ∀ (x : ℝ) (l : List ℝ), Ordered (x::l) → candidates (x::l) ⊆ S → changes x l ≤ k

theorem Separated.subset (d : Separated S) (e : T ⊆ S) : Separated T := by
  intro x h
  obtain ⟨a,b,k⟩ := d _ (e h)
  exact ⟨a,b,fun r => k (closure_mono e r)⟩

theorem Separated.active (d : Separated S) (h : x ∈ S) : Active x := by
  obtain ⟨a,b,c⟩ := d _ h
  have u : x ≠ 1/2 := fun f => c (by rw [show 1-x=x by linarith];exact subset_closure h)
  refine ⟨lt_min_iff.mpr ⟨a,by linarith⟩,min_lt_iff.mpr ?_⟩
  rcases u.lt_or_gt with p|p
  · exact Or.inl p
  exact Or.inr (by linarith)

theorem dist_mirror (e : side x ≠ side y) : dist y (1-x) = |minor y - minor x| := by
  rw [Real.dist_eq]
  unfold PortCut.side at e
  split_ifs at e with p q q'
  · exact False.elim (e rfl)
  · rw [PortCut.left p,PortCut.right q,← abs_neg (1-y-x)]
    congr 1
    ring
  · rw [PortCut.right p,PortCut.left q']
  exact False.elim (e rfl)

theorem Separated.near (d : Separated S) (h : x ∈ S) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ S, side x ≠ side y → δ ≤ |minor y - minor x| := by
  have c := (d x h).2.2
  rw [Metric.mem_closure_iff] at c
  push_neg at c
  obtain ⟨δ,p,k⟩ := c
  refine ⟨δ,p,fun y s e => ?_⟩
  rw [← dist_mirror e,dist_comm]
  exact k y s

theorem necessary (h : S ⊆ Set.Icc (0:ℝ) 1) (r : SignTest S n) : Separated S := by
  obtain ⟨P,w,g⟩ := r
  have e : closure S ⊆ {x | 0 ≤ P.eval x} :=
    closure_minimal (fun x a => (g x a).le) (isClosed_le continuous_const P.continuous)
  intro x a
  have k := g x a
  have b : 0 < x := (h a).1.lt_of_ne (by intro z;rw [← z,w.zero] at k;exact lt_irrefl _ k)
  have u : x < 1 := (h a).2.lt_of_ne (by
    intro z
    rw [z,show (1:ℝ) = 1-0 by ring,w.reverse,w.zero,neg_zero] at k
    exact lt_irrefl _ k)
  refine ⟨b,u,fun q => ?_⟩
  have v : 0 ≤ P.eval (1-x) := e q
  rw [w.reverse] at v
  exact (neg_neg_of_pos k).not_ge v

end ClockNetwork.PortSet
