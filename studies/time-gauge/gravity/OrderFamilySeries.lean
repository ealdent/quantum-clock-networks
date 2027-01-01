import OrderFamilyLift

/-! # Existence and uniqueness of a coherent all-order solution -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace Family
variable {B : Theory} {S : Sector B} {n k l : ℤ} {p q : E}

def degree (i : ℕ) : ℤ := (i:ℤ)+2

theorem deg_pos (i : ℕ) : 0 < degree i := by unfold degree; omega

theorem deg_succ (i : ℕ) : degree (i+1) = degree i + 1 := by unfold degree; omega

structure Series (S : Sector B) (p : E) (f : ℕ → E) : Prop where
  origin : f 0 = p
  solves : ∀ i, Holds S (degree i) (f i)
  step : ∀ i, Piece S (degree i) (f i - f (i+1))

theorem Holds.next (i : ℕ) (h : Holds S (degree i) p) :
    ∃ v : {v : E // Holds S (degree (i+1)) v}, Piece S (degree i) (p-v.val) := by
  obtain ⟨v,b,a⟩ := h.lift (deg_pos i)
  exact ⟨⟨v,deg_succ i ▸ a⟩,b⟩

theorem Holds.series (h : Holds S 2 p) : ∃ f, Series S p f := by
  let seq : (i : ℕ) → {v : E // Holds S (degree i) v} := Nat.rec
    (motive := fun i => {v : E // Holds S (degree i) v}) ⟨p,h⟩
    (fun i v => (v.property.next i).choose)
  exact ⟨fun i => (seq i).val,rfl,fun i => (seq i).property,
    fun i => ((seq i).property.next i).choose_spec⟩

variable {f g : ℕ → E}

theorem Series.coherent (h : Series S p f) {i j : ℕ} (d : i ≤ j) :
    Exact S (degree i) (f j - f i) := by
  induction j, d using Nat.le_induction with
  | base => rw [sub_self]; exact .zero
  | succ j d ih =>
    have t := ih.sub (Exact.term (by unfold degree; omega : degree i ≤ degree j) (h.step j))
    rwa [sub_sub_sub_cancel_left] at t

theorem next_unique {x y : E} (hn : 0 < n) (a : Piece S n (p-x)) (b : Piece S n (q-y))
    (e : p-q ∈ S.null) (u : Small S (n+1) (U[B] x)) (v : Small S (n+1) (U[B] y)) :
    x-y ∈ S.null := by
  have s : Piece S n ((p-q)-(x-y)) := by
    rw [sub_sub_sub_comm]
    exact a.sub b
  have r := s.toBlock.injective hn
  suffices t : (p-q)-(x-y) ∈ S.null by
    simpa only [sub_sub_cancel] using S.null.sub_mem e t
  apply r
  rw [map_sub U[B],map_sub U[B] x y]
  exact Small.sub (Small.discard (S.preserves_null (S.normal 1) e)) (u.sub v)

theorem Series.unique (h : Series S p f) (b : Series S q g) (e : p-q ∈ S.null) (i : ℕ) :
    f i - g i ∈ S.null := by
  induction i with
  | zero => rwa [h.origin,b.origin]
  | succ i ih =>
    have u := (h.solves (i+1)).error 1
    have v := (b.solves (i+1)).error 1
    rw [deg_succ] at u v
    exact next_unique (deg_pos i) (h.step i) (b.step i) ih u v

#print axioms Holds.series
#print axioms Series.coherent
#print axioms Series.unique
end Family
end Order

end ADM.Quantum.Response
