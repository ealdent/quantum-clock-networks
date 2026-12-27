import Formal.ClockQuantum

/-!
Two arbitrary finite quantum systems. A tick of one register acts
only on that factor, even on entangled inputs. Their relative readings
need not be synchronised.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands

variable {A D : Type} [Fintype A] [Fintype D]

open scoped ComplexConjugate

structure Gate (A : Type) [Fintype A] where
  entry : A → A → ℂ
  unit : ∀ j k, (∑ i, entry i j * conj (entry i k)) = if j = k then 1 else 0

abbrev Spin (A D : Type) := A × D → ℂ

variable (l : Gate A) (r : Gate D)

def Gate.apply (s : Gate A) (x : A → ℂ) (i : A) := ∑ j, s.entry i j * x j

def first (l : Gate A) (x : Spin A D) (i : A × D) :=
  l.apply (fun j => x (j,i.2)) i.1

def second (r : Gate D) (x : Spin A D) (i : A × D) :=
  r.apply (fun j => x (i.1,j)) i.2

omit [Fintype D] in
theorem Gate.norm (x : A → ℂ) : weight (l.apply x) = weight x := by
  apply Complex.ofReal_injective
  simp only [weight,Complex.ofReal_sum,← Complex.mul_conj,Gate.apply,map_sum,map_mul,sum_mul,mul_sum]
  have aux (i j k) : l.entry i j * x j * (conj (l.entry i k) * conj (x k)) =
      l.entry i j * conj (l.entry i k) * (x j * conj (x k)) := by ring
  simp only [aux]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  simp only [← sum_mul,l.unit]
  simp

theorem first_norm (x : Spin A D) : weight (first l x) = weight x := by
  simp only [weight,Fintype.sum_prod_type]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun d _ => l.norm (fun j => x (j,d))

theorem second_norm (x : Spin A D) : weight (second r x) = weight x := by
  simp only [weight,Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => r.norm (fun j => x (a,j))

omit [Fintype D] in
theorem first_zero : first l (0:Spin A D) = 0 := by
  funext i; simp [first,Gate.apply]

omit [Fintype A] in
theorem second_zero : second r (0:Spin A D) = 0 := by
  funext i; simp [second,Gate.apply]

theorem independent : Function.Commute (first l : Spin A D → _) (second r) := by
  intro x; funext i
  simp only [first,second,Gate.apply,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

def evolve (a b : ℕ) (x : Spin A D) := (first l)^[a] ((second r)^[b] x)

def pulse (d : Bool → Bool) (x : Spin A D) :=
  let y := if d false then second r x else x
  if d true then first l y else y

theorem pulse_zero (d : Bool → Bool) : pulse l r d 0 = 0 := by
  simp [pulse,first_zero,second_zero]

theorem pulse_norm (d : Bool → Bool) (x : Spin A D) :
    weight (pulse l r d x) = weight x := by
  unfold pulse; split_ifs <;> simp [first_norm,second_norm]

theorem next_first (a b : ℕ) (x : Spin A D) :
    evolve l r (a+1) b x = first l (evolve l r a b x) := Function.iterate_succ_apply' ..

theorem next_second (a b : ℕ) (x : Spin A D) :
    evolve l r a (b+1) x = second r (evolve l r a b x) := by
  unfold evolve
  rw [Function.iterate_succ_apply']
  exact ((independent l r).iterate_left a) _

theorem simultaneous (a b : ℕ) (x : Spin A D) (d : Bool → Bool) :
    evolve l r (if d true then a+1 else a) (if d false then b+1 else b) x =
      pulse l r d (evolve l r a b x) := by
  cases ht : d true <;> cases hf : d false <;> simp [pulse,hf,ht,next_first,next_second]

theorem evolve_norm (a b : ℕ) (x : Spin A D) : weight (evolve l r a b x) = weight x := by
  induction a with
  | zero =>
    induction b with
    | zero => rfl
    | succ b ih => rw [next_second,second_norm,ih]
  | succ a ih => rw [next_first,first_norm,ih]

end ClockNetwork.Hands
