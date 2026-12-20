import Formal.ClockPortSetRuns

/-!
A cut separating two runs need not lie in an unused interval. The midpoint of the supremum and infimum works even when they coincide at an omitted population.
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

theorem away_left (d : Separated S) (h : (rest S).Nonempty) (a : x ∈ lead S) :
    minor x < sInf (minor '' rest S) := by
  obtain ⟨δ,p,m⟩ := d.near a.1
  refine lt_of_lt_of_le (lt_add_of_pos_right (minor x) p) (le_csInf (h.image _) ?_)
  rintro _ ⟨y,b,rfl⟩
  obtain ⟨z,c,q,e⟩ := other d a b
  have v := m _ c.1 e
  rw [abs_of_pos (sub_pos.mpr (before a c))] at v
  linarith

theorem away_right (d : Separated S) (e : (lead S).Nonempty) (b : y ∈ rest S) :
    sSup (minor '' lead S) < minor y := by
  obtain ⟨x,a⟩ := e
  obtain ⟨z,c,q,f⟩ := other d a b
  obtain ⟨δ,p,m⟩ := d.near c.1
  refine lt_of_le_of_lt (csSup_le (Set.Nonempty.image minor ⟨x,a⟩) ?_)
    ((sub_lt_self _ p).trans_le q)
  rintro _ ⟨u,r,rfl⟩
  have v := m _ r.1 (by rw [same r a];exact f.symm)
  rw [abs_of_neg (sub_neg.mpr (before r c))] at v
  linarith

theorem cut (d : Separated S) (e : (lead S).Nonempty) (h : (rest S).Nonempty) :
    ∃ t : ℝ, t < 1/2 ∧ (∀ x ∈ lead S, minor x < t) ∧ ∀ y ∈ rest S, t < minor y := by
  let A := minor '' lead S
  let B := minor '' rest S
  have g : BddAbove A := by
    refine ⟨1/2,?_⟩
    rintro _ ⟨x,a,rfl⟩
    exact (d.active a.1).2.le
  have u : BddBelow B := by
    refine ⟨0,?_⟩
    rintro _ ⟨y,b,rfl⟩
    exact (d.active b.1).1.le
  let t := (sSup A + sInf B)/2
  have v (y : ℝ) (b : y ∈ rest S) : t < minor y := by
    have j : sSup A < minor y := away_right d e b
    have k : sInf B ≤ minor y := csInf_le u ⟨y,b,rfl⟩
    unfold t
    linarith
  obtain ⟨y,b⟩ := h
  refine ⟨t,(v y b).trans (d.active b.1).2,?_,v⟩
  intro x a
  have j : minor x < sInf B := away_left d ⟨y,b⟩ a
  have k : minor x ≤ sSup A := le_csSup g ⟨x,a,rfl⟩
  unfold t
  linarith

end ClockNetwork.PortSet
