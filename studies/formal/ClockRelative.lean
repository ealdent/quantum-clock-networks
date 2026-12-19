import Formal.ClockLag

/-!
An exact condition on the input and gates for opposite, relational
unitary trajectories. Common advances of both hands are invisible
on the chosen input ray.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Hands
open Token Circle

variable {n : ℕ} [NeZero n] [Fact (2 < n)]

open scoped ComplexConjugate

variable {A D B : Type} [Fintype A] [Fintype D]
variable (l : Gate A) (r : Gate D) (f : Policy (graph n) B)
variable [Fintype B] (w : Spin A D)

def Matched := ∃ c : ℂ, Complex.normSq c = 1 ∧
  evolve l r 1 1 w = fun s => c * w s

omit [NeZero n] [Fact (2 < n)] [Fintype B] in
theorem combine (a b p q : ℕ) :
    evolve l r (a+p) (b+q) w = evolve l r a b (evolve l r p q w) := by
  simp only [evolve,Function.iterate_add_apply]
  exact congrArg (first l)^[a] (((independent l r).iterate_left p).iterate_right b _)

omit [NeZero n] [Fact (2 < n)] [Fintype B] in
theorem common (h : Matched l r w) (a b k : ℕ) :
    ∃ c : ℂ, Complex.normSq c = 1 ∧ ∀ s,
      evolve l r (a+k) (b+k) w s = c * evolve l r a b w s := by
  obtain ⟨d,q,e⟩ := h
  induction k with
  | zero => exact ⟨1,Complex.normSq_one,fun _ => (one_mul _).symm⟩
  | succ k ih =>
    obtain ⟨c,u,v⟩ := ih
    refine ⟨d*c,by rw [Complex.normSq_mul,u,q,mul_one],fun s => ?_⟩
    rw [← Nat.add_assoc,← Nat.add_assoc,combine,e,evolve_scale]
    simp only [v,mul_assoc]

theorem relative (hw : weight w = 1) (h : Matched l r w) (d : ℕ) (s t : A × D) :
    reduce (state l r f w) (lag d) s t =
      (mass n d:ℂ) * evolve l r d 0 w s * conj (evolve l r d 0 w t) := by
  rw [← lag_mass l r f w hw,conditional _ _ _ _ hw]
  intro a b p
  have e : a = b+d := by by_contra r; simp [lag,r] at p
  rw [e,Nat.add_comm]
  simpa only [zero_add] using common l r w h d 0 b

theorem relative_reverse (hw : weight w = 1) (h : Matched l r w) (d : ℕ) (s t : A × D) :
    reduce (state l r f w) (fun a b => lag d b a) s t =
      (mass n d:ℂ) * evolve l r 0 d w s * conj (evolve l r 0 d w t) := by
  rw [← reverse_mass l r f w hw,conditional _ _ _ _ hw]
  intro a b p
  have e : b = a+d := by by_contra r; simp [lag,r] at p
  rw [e,Nat.add_comm]
  simpa only [zero_add] using common l r w h 0 d a

end ClockNetwork.Hands
