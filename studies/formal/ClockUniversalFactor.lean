import Formal.ClockUniversalCode

/-!
If the diagonal response on the initial cells is
constant, it factors out on the entire legal subspace.
The reference can start in any fixed pure state.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Universal
open Readout Resonance Register Offset

variable {X Y : Type} [Fintype X] [Fintype Y] {d : ℕ} [NeZero d]

open Apparatus
variable (d2 : 2 ≤ d) (L : Model d X Y) (T : Operator (Space d X × Y)) (t : Sharp L T)
variable (r s : Y → ℂ)
def sameStart :=
  ∀ p : Choice d, entry L T p p start start r s = block L T r s

include d2 t
theorem factor (k : sameStart L T r s)
    {u v : Space d X → ℂ} (a : Within L u) (b : Within L v) :
    dot (product u r) (T (product v s)) = dot u v * block L T r s := by
  obtain ⟨x,rfl⟩ := a
  obtain ⟨y,rfl⟩ := b
  rw [code_product,code_product,inner_expansion,code,left_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [right_sum,mul_assoc]
  congr 1
  rw [sum_mul]
  refine sum_congr rfl fun j _ => ?_
  change y j * entry L T i.1 j.1 i.2 j.2 r s = _ * _ * _
  rw [structure_sharp d2 L T t,k,vector,vector,pair_cell]
  split <;> simp

theorem common_test (k : Coherent L T)
    {u v : Space d X → ℂ} (a : Within L u) (b : Within L v) :
    dot (product u r) (T (product v s)) = dot u v * block L T r s :=
  factor d2 L T t r s (fun p => constant_start d2 L T t k p r s) a b

theorem common_mean (k : Coherent L T)
    {u : Space d X → ℂ} (a : Within L u) (w : weight u = 1) :
    mean T (product u r) = (block L T r r).re := by
  rw [mean,common_test d2 L T t r r k a a,dot_self,w,Complex.ofReal_one,one_mul]

theorem prepared (k : Coherent L T)
    (φ ψ : Source d) (a : weight φ = 1) (b : weight ψ = 1) :
    mean T (product (Offset.prepare L.A L.B φ ψ) r) = (block L T r r).re := by
  refine common_mean d2 L T t r k ⟨_,special L _⟩ ?_
  rw [Offset.prepare,encode_weight,inputs_weight,a,b,mul_one]

end ClockNetwork.Universal
