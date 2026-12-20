import Formal.ClockLagMomentWitness

/-!
A finite spacing exam forces four extra ports per side change for any sign response in the specified cone. The population-dependent averaging is only an impossibility proof.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LagMoment
open Readout Resonance Register Offset Apparatus Grouped

open Filter Topology
open scoped Real Matrix
variable {N i j e a b k m n : ℕ} {h u δ p t x : ℝ} {S : Set ℝ}
open PortPoly (Witness)
open PortCut (Ordered changes candidates)
variable {f g : ℝ → ℝ → ℝ}
open Polynomial

variable {l : List ℝ}

theorem test (A : Scheme (candidates (x::l)) N) (d : Ordered (x::l))
    (r : Terms n f) (k : n ≤ N) (δ : ℝ)
    (g : ∀ p ∈ x::l, ∀ j, 0 < PortPoly.skew p * f p (node N A.ratio δ j)) :
    4 * changes x l ≤ n := by
  obtain ⟨P,w,y⟩ := compress A δ r k
  have q (p : ℝ) (s : p ∈ x::l) : 0 < P.eval p := by
    obtain ⟨a,b⟩ := lt_min_iff.mp (d.1 p s).1
    rw [y p ⟨a,by linarith⟩]
    exact A.pos s _ (g p s)
  have v := PortCut.required w d q
  omega

theorem create (d : Ordered (x::l)) (N : ℕ) : Nonempty (Scheme (candidates (x::l)) N) := by
  apply exists_scheme
  · rw [show candidates (x::l) = ↑(x::l).toFinset by ext z;simp [PortCut.candidates]]
    exact (x::l).toFinset.finite_toSet
  intro p s
  obtain ⟨a,b⟩ := lt_min_iff.mp (d.1 p s).1
  exact ⟨a,by linarith⟩

def gap (A : Scheme S N) (δ : ℝ) (j : Keys N) :=
  Real.arccos (1 - node N A.ratio δ j)

theorem at_step (A : Scheme S N) (s : t ∈ Set.Ioo (0:ℝ) π) (b : 0 < δ)
    (c : δ ≤ PortRead.gain t) (j : Keys N) :
    gap A δ j ∈ Set.Ioc (0:ℝ) t ∧ PortRead.gain (gap A δ j) = node N A.ratio δ j := by
  obtain ⟨u,v⟩ := values A.positive A.small b j
  have m := v.trans c
  unfold PortRead.gain at m
  have q : Real.cos (gap A δ j) = 1-node N A.ratio δ j :=
    Real.cos_arccos (by linarith [Real.neg_one_le_cos t]) (by linarith)
  refine ⟨⟨Real.arccos_pos.mpr (by linarith),?_⟩,by rw [PortRead.gain,q];ring⟩
  by_contra! g
  have z := Real.strictAntiOn_cos (show t ∈ Set.Icc (0:ℝ) π from ⟨s.1.le,s.2.le⟩)
    (show gap A δ j ∈ Set.Icc (0:ℝ) π from ⟨(s.1.trans g).le,Real.arccos_le_pi _⟩) g
  linarith

theorem interval (d : Ordered (x::l)) (r : Terms n f) (s : t ∈ Set.Ioo (0:ℝ) π)
    (g : ∀ p ∈ x::l, ∀ v ∈ Set.Ioc (0:ℝ) t, 0 < PortPoly.skew p * f p (PortRead.gain v)) :
    4 * changes x l ≤ n := by
  obtain ⟨A⟩ := create d n
  apply test A d r le_rfl (PortRead.gain t)
  intro p a j
  obtain ⟨b,c⟩ := at_step A s (PortRead.gains s).1 le_rfl j
  rw [← c]
  exact g p a _ b

end ClockNetwork.LagMoment
