import LieCompressMoments

/-! # Arbitrarily nested commutators and their formal word expansion -/
noncomputable section
namespace ADM.Quantum.LieCompress
open Matrix
open scoped BigOperators Matrix ComplexConjugate
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 2500

inductive Bracket (ι : Type) where
  | gen (i : ι)
  | comm (x y : Bracket ι)

namespace Bracket
variable {ι I E : Type}

def degree : Bracket ι → ℕ
  | gen _ => 1
  | comm x y => x.degree + y.degree

theorem positive (q : Bracket ι) : 0 < q.degree := by
  induction q with
  | gen _ => exact Nat.zero_lt_one
  | comm x y hx hy => exact add_pos hx hy

def eval [Fintype I] (A : ι → Mat I) : Bracket ι → Mat I
  | gen i => A i
  | comm x y => eval A x * eval A y - eval A y * eval A x

/-- Evaluate the signed associative expansion against any table of values.
No multiplication on the target is needed. -/
def expand {X : Type} [Sub X] : Bracket ι → (List ι → X) → X
  | gen i, F => F [i]
  | comm x y, F => x.expand fun u => y.expand fun v => F (u ++ v) - F (v ++ u)

theorem expand_eq {X : Type} [Sub X] (q : Bracket ι) {F G : List ι → X}
    (h : ∀ w, w.length = q.degree → F w = G w) :
    q.expand F = q.expand G := by
  induction q generalizing F G with
  | gen i => exact h [i] rfl
  | comm x y hx hy =>
    rw [expand,expand]
    apply hx
    intro u hu
    apply hy
    intro v hv
    rw [h (u++v) (by rw [List.length_append,hu,hv,degree]),
      h (v++u) (by rw [List.length_append,hu,hv,degree,Nat.add_comm])]

theorem expand_map {X Y : Type} [Sub X] [Sub Y] (q : Bracket ι)
    (f : X → Y) (hf : ∀ x y, f (x-y) = f x - f y) (F : List ι → X) :
    q.expand (fun w => f (F w)) = f (q.expand F) := by
  induction q generalizing F with
  | gen i => rfl
  | comm x y hx hy =>
    rw [expand,expand,← hx]
    apply x.expand_eq
    intro u _
    rw [← hy]
    exact y.expand_eq fun v _ => (hf _ _).symm

theorem expand_add {X : Type} [AddCommGroup X] (q : Bracket ι) (F G : List ι → X) :
    q.expand (fun w => F w + G w) = q.expand F + q.expand G := by
  induction q generalizing F G with
  | gen i => rfl
  | comm x y hx hy =>
    rw [expand,expand,expand,← hx]
    apply x.expand_eq
    intro u _
    rw [← hy]
    exact y.expand_eq fun v _ => by abel

theorem expand_word [Fintype I] [DecidableEq I] (q : Bracket ι) (A : ι → Mat I) :
    q.expand (word A) = eval A q := by
  induction q with
  | gen i => simp [expand,eval,word]
  | comm x y hx hy =>
    let H := fun a b : Mat I => a * b - b * a
    have hl (a b c : Mat I) : H a (b-c) = H a b - H a c := by
      unfold H
      rw [Matrix.mul_sub,Matrix.sub_mul,sub_sub_sub_comm]
    have hr (a b c : Mat I) : H (a-b) c = H a c - H b c := by
      unfold H
      rw [Matrix.sub_mul,Matrix.mul_sub,sub_sub_sub_comm]
    rw [expand,eval,← hx,← hy]
    change _ = H _ _
    rw [← x.expand_map (fun a => H a (y.expand (word A))) (fun _ _ => hr _ _ _) (word A)]
    apply x.expand_eq
    intro u _
    rw [← y.expand_map (H (word A u)) (hl _) (word A)]
    exact y.expand_eq fun v _ => by rw [word_append,word_append]

theorem trace_eval [Fintype I] (A : ι → Mat I) (h : ∀ i, (A i).trace = 0)
    (q : Bracket ι) : (eval A q).trace = 0 := by
  cases q with
  | gen i => exact h i
  | comm x y => rw [eval,trace_sub,trace_mul_comm,sub_self]

theorem compression [Fintype I] [DecidableEq I]
    (A : ι → Mat I) (V : Matrix I E ℂ) (q : Bracket ι) :
    q.expand (fun w => compress V (word A w)) = compress V (eval A q) := by
  rw [q.expand_map (compress V) (compress_sub V) (word A),q.expand_word]

theorem scalar_trace [Fintype I] [DecidableEq I] (E : Type) [DecidableEq E]
    (A : ι → Mat I) (h : ∀ i, (A i).trace = 0) (q : Bracket ι) :
    q.expand (fun w => average E (word A w)) = 0 := by
  have hsub (a b : Mat I) : average E (a-b) = average E a - average E b := by
    rw [average,average,average,trace_sub,sub_smul,smul_sub]
  rw [q.expand_map (average E) hsub (word A),q.expand_word,average,trace_eval A h,
    zero_smul,smul_zero]

#print axioms Bracket
#print axioms degree
#print axioms positive
#print axioms eval
#print axioms expand
#print axioms expand_eq
#print axioms expand_map
#print axioms expand_add
#print axioms expand_word
#print axioms trace_eval
#print axioms compression
#print axioms scalar_trace
end Bracket
end ADM.Quantum.LieCompress
