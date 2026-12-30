import ModularTime.ChainReturns

noncomputable section
namespace ModularTime.Transport
open Finset
variable {I R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Leftmost factor acts last. -/
def product (D : I → Module.End R V) : List I → Module.End R V
  | [] => 1
  | i::l => D i * product D l

/-- A nearest-neighbour recurrence. The coordinates can be padded
with zero rows after the terminal site. -/
structure Row (D : I → Module.End R V) (x : V) (q : ℕ → V →ₗ[R] R) where
  up : I → ℕ → R
  down : I → ℕ → R
  stay : I → ℕ → R
  at_zero : q 0 x=1
  above : ∀ i, q (i+1) x=0
  first : ∀ a v, q 0 (D a v)=stay a 0*q 0 v+down a 0*q 1 v
  step : ∀ a i v, q (i+1) (D a v)=up a i*q i v+
    stay a (i+1)*q (i+1) v+down a (i+1)*q (i+2) v

def out (f : I → ℕ → R) : List I → R
  | [] => 1
  | a::l => f a l.length * out f l

variable {D : I → Module.End R V} {x : V} {q : ℕ → V →ₗ[R] R}
variable (h : Row D x q)
include h

theorem Row.light (l : List I) (k : ℕ) (w : l.length < k) :
    q k (product D l x) = 0 := by
  induction l generalizing k with
  | nil =>
    cases k with
    | zero => simp at w
    | succ i => exact h.above i
  | cons a l ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [List.length_cons] at w
      rw [product,Module.End.mul_apply,h.step,ih k (by omega),ih (k+1) (by omega),
        ih (k+2) (by omega)]
      ring

theorem Row.arrival (l : List I) : q l.length (product D l x) = out h.up l := by
  induction l with
  | nil => exact h.at_zero
  | cons a l ih =>
    rw [product,Module.End.mul_apply,List.length_cons,h.step,ih,
      h.light l (l.length+1) (by omega),h.light l (l.length+2) (by omega),out]
    ring

theorem Row.first_delay (a : I) (m : ℕ) :
    q m ((D a ^ (m+1)) x) =
    (∏ i ∈ range m, h.up a i)*(∑ i ∈ range (m+1), h.stay a i) := by
  have same (k : ℕ) : product D (List.replicate k a)=D a^k := by
    induction k with
    | zero => simp [product]
    | succ k ih => rw [List.replicate_succ,product,ih,pow_succ']
  have edge (m : ℕ) : q m ((D a^m) x)=∏ i ∈ range m, h.up a i := by
    have t := h.arrival (List.replicate m a)
    rw [List.length_replicate,same] at t
    rw [t]
    clear t
    induction m with
    | zero => simp [out]
    | succ m ih =>
      rw [List.replicate_succ,out,List.length_replicate,ih,prod_range_succ,mul_comm]
  induction m with
  | zero => simp [h.first,h.at_zero,h.above]
  | succ m ih =>
    have z : q (m+2) ((D a^(m+1)) x)=0 := by
      rw [← same]
      exact h.light _ _ (by simp)
    rw [pow_succ' _ (m+1),Module.End.mul_apply,h.step,ih,edge,z,prod_range_succ,
      sum_range_succ _ (m+1)]
    ring

end ModularTime.Transport

