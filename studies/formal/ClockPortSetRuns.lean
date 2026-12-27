import Formal.ClockPortSetInitial

/-!
A nonempty remainder uses up at least one change. Members of its first run have the opposite orientation.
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

theorem other (d : Separated S) (a : x ∈ lead S) (b : y ∈ rest S) :
    ∃ z ∈ rest S, minor z ≤ minor y ∧ side x ≠ side z := by
  by_cases g : side x = side y
  · obtain ⟨z,f,j,m⟩ := earlier d b
    have u : side x ≠ side z := g ▸ m.symm
    exact ⟨z,⟨f,fun h => u (same a h)⟩,j.le,u⟩
  exact ⟨y,b,le_rfl,g⟩

theorem heads (d : Separated S) (a : x ∈ lead S) (b : y ∈ lead (rest S)) :
    side x ≠ side y := by
  obtain ⟨z,h,p,e⟩ := other d a b.1
  rwa [← b.2 z h p]

theorem fewer (d : Separated S) (a : x ∈ lead S) (c : Bound S k)
    (u : Ordered (y::l)) (v : candidates (y::l) ⊆ rest S) :
    1 + changes y l ≤ k := by
  have b : y ∈ rest S := v (by simp [candidates])
  have t : candidates (y::l) ⊆ S := fun _ h => (v h).1
  obtain ⟨z,h,p,e⟩ := other d a b
  by_cases r : side x = side y
  · have q : minor z < minor y := by
      have f : side y ≠ side z := by rwa [← r]
      obtain ⟨δ,g,m⟩ := d.near b.1
      have w := m _ h.1 f
      rw [abs_of_nonpos (sub_nonpos.mpr p)] at w
      linarith
    obtain ⟨o,j⟩ := add_head d h.1 q u t
    have w := c z (y::l) o j
    rwa [PortCut.changes,if_neg (show side z ≠ side y by rw [← r];exact e.symm)] at w
  obtain ⟨o,j⟩ := add_head d a.1 (before a b) u t
  have w := c x (y::l) o j
  rwa [PortCut.changes,if_neg r] at w

theorem decrease (d : Separated S) (a : x ∈ lead S) (c : Bound S k) (h : (rest S).Nonempty) :
    0 < k ∧ Bound (rest S) (k-1) := by
  constructor
  · obtain ⟨y,g⟩ := h
    have u : Ordered [y] := ⟨by simpa using d.active g.1,by simp⟩
    have v : candidates [y] ⊆ rest S := by
      intro z p
      rwa [show z = y from List.mem_singleton.mp p]
    have q := fewer d a c u v
    omega
  intro y l u v
  have w := fewer d a c u v
  omega

end ClockNetwork.PortSet
