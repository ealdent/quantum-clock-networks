import Formal.ClockPortSetResult

/-!
Closing the population set can add a reflected pair or an endpoint. The finite ordered words of active side labels are unchanged.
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

theorem nearby (a : Active x) (p : x ∈ closure S) (u : z < minor x) (v : minor x < t) :
    ∃ y ∈ S, Active y ∧ side x = side y ∧ z < minor y ∧ minor y < t := by
  have cont : Continuous minor := continuous_id.min (continuous_const.sub continuous_id)
  let A := minor ⁻¹' (Set.Ioo z t ∩ Set.Ioo 0 (1/2))
  have f : IsOpen A := (isOpen_Ioo.inter isOpen_Ioo).preimage cont
  have b : x ∈ A := ⟨⟨u,v⟩,a⟩
  by_cases h : x < 1/2
  · obtain ⟨y,⟨⟨j,k⟩,r⟩,s⟩ := mem_closure_iff.mp p (A ∩ Set.Iio (1/2)) (f.inter isOpen_Iio) ⟨b,h⟩
    exact ⟨y,s,k,by rw [PortCut.side,PortCut.side,if_pos h,if_pos (show y < 1/2 from r)],j⟩
  have q : 1/2 < x := by
    have w := a.2
    rw [PortCut.right h] at w
    linarith
  obtain ⟨y,⟨⟨j,k⟩,r⟩,s⟩ := mem_closure_iff.mp p (A ∩ Set.Ioi (1/2)) (f.inter isOpen_Ioi) ⟨b,q⟩
  have o : 1/2 < y := r
  exact ⟨y,s,k,by rw [PortCut.side,PortCut.side,if_neg h,if_neg o.not_gt],j⟩

theorem approximate (d : Ordered (x::l)) (r : candidates (x::l) ⊆ closure S)
    (u : z < minor x) :
    ∃ y m, Ordered (y::m) ∧ candidates (y::m) ⊆ S ∧ z < minor y ∧ side x = side y ∧
      changes x l = changes y m := by
  induction l generalizing x z with
  | nil =>
    have a := d.1 x (by simp)
    obtain ⟨y,h,b,j,k,_⟩ := nearby a (r (by simp [candidates])) u a.2
    refine ⟨y,[],⟨by simpa using b,by simp⟩,?_,k,j,rfl⟩
    intro q w
    rwa [show q = y from List.mem_singleton.mp w]
  | cons w l ih =>
    obtain ⟨a,b,c⟩ := PortCut.tail d
    obtain ⟨y,h,g,j,k,f⟩ := nearby a (r (by simp [candidates])) u b
    obtain ⟨q,m,o,i,t,p,e⟩ := ih c (fun _ r' => r (List.mem_cons_of_mem _ r')) f
    have s : candidates (y::q::m) ⊆ S := by
      intro a h'
      rcases List.mem_cons.mp h' with rfl|v
      · exact h
      exact i v
    refine ⟨y,q::m,⟨?_,List.pairwise_cons.mpr ⟨?_,o.2⟩⟩,s,k,j,?_⟩
    · intro a h'
      rcases List.mem_cons.mp h' with rfl|v
      · exact g
      exact o.1 a v
    · intro a h'
      rcases List.mem_cons.mp h' with rfl|v
      · exact t
      exact t.trans ((List.pairwise_cons.mp o.2).1 a v)
    rw [PortCut.changes,PortCut.changes,j,p,e]

theorem bound_closure : Bound (closure S) k ↔ Bound S k := by
  constructor
  · exact fun c x l d r => c x l d (r.trans subset_closure)
  intro c x l d r
  obtain ⟨y,m,o,g,_,_,j⟩ := approximate d r (d.1 x (by simp)).1
  rw [j]
  exact c y m o g

end ClockNetwork.PortSet
