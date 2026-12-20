import Formal.ClockPortSetSeparation

/-!
The first run consists of the populations below which the side has never changed. A bounded number of changes forces a first run even without a least element.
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

def lead (S : Set ℝ) : Set ℝ :=
  {x | x ∈ S ∧ ∀ y ∈ S, minor y ≤ minor x → side y = side x}

def rest (S : Set ℝ) := S \ lead S

theorem earlier (d : Separated S) (h : x ∈ rest S) :
    ∃ y ∈ S, minor y < minor x ∧ side y ≠ side x := by
  have k : ¬ ∀ y ∈ S, minor y ≤ minor x → side y = side x := fun u => h.2 ⟨h.1,u⟩
  push_neg at k
  obtain ⟨y,b,p,r⟩ := k
  obtain ⟨δ,e,f⟩ := d.near h.1
  have v := f y b r.symm
  rw [abs_of_nonpos (sub_nonpos.mpr p)] at v
  exact ⟨y,b,by linarith,r⟩

theorem add_head (d : Separated S) (a : y ∈ S) (b : minor y < minor x)
    (u : Ordered (x::l)) (v : candidates (x::l) ⊆ S) :
    Ordered (y::x::l) ∧ candidates (y::x::l) ⊆ S := by
  have p : candidates (y::x::l) ⊆ S := by
    intro z h
    rcases List.mem_cons.mp h with rfl|q
    · exact a
    exact v q
  refine ⟨⟨fun _ h => d.active (p h),List.pairwise_cons.mpr ⟨?_,u.2⟩⟩,p⟩
  intro z r
  rcases List.mem_cons.mp r with rfl|q
  · exact b
  exact b.trans ((List.pairwise_cons.mp u.2).1 z q)

theorem initial (d : Separated S) (e : S.Nonempty) (b : Bound S k) :
    (lead S).Nonempty := by
  by_contra h
  have c (i : ℕ) : ∃ x l, Ordered (x::l) ∧ candidates (x::l) ⊆ S ∧ i ≤ changes x l := by
    induction i with
    | zero =>
      obtain ⟨x,a⟩ := e
      refine ⟨x,[],⟨?_,by simp⟩,?_,Nat.zero_le _⟩
      · simpa using d.active a
      intro y q
      rwa [show y = x from List.mem_singleton.mp q]
    | succ i ih =>
      obtain ⟨x,l,u,v,w⟩ := ih
      have s : x ∈ rest S := ⟨v (by simp [candidates]),fun t => h ⟨x,t⟩⟩
      obtain ⟨y,a,f,r⟩ := earlier d s
      obtain ⟨o,g⟩ := add_head d a f u v
      exact ⟨y,x::l,o,g,by rw [PortCut.changes,if_neg r];omega⟩
  obtain ⟨x,l,u,v,w⟩ := c (k+1)
  exact Nat.not_succ_le_self k (w.trans (b x l u v))

theorem same (a : x ∈ lead S) (b : y ∈ lead S) : side x = side y := by
  rcases le_total (minor x) (minor y) with p|p
  · exact b.2 x a.1 p
  exact (a.2 y b.1 p).symm

theorem before (a : x ∈ lead S) (b : y ∈ rest S) : minor x < minor y := by
  by_contra! u
  apply b.2
  refine ⟨b.1,fun z h p => ?_⟩
  exact (a.2 z h (p.trans u)).trans (a.2 y b.1 u).symm

end ClockNetwork.PortSet
