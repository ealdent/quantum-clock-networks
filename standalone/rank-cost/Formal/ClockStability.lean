import Formal.ClockFidelity
import Formal.ClockGapLimit

/-!
An energy certificate for any record event. It applies to arbitrary
vectors on the full single-particle basis, without projecting away
defects, and also to normalized ensembles of such preparations.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Token

variable {V B : Type} {G : SimpleGraph V} [DecidableEq V]

open scoped ComplexConjugate
open Readout Intervention
variable [Fintype V] [Fintype B] (f : Policy G B) (u : State G B → ℂ)

theorem translate (c : ℂ) :
    energy f (fun x => u x - c * ground f x) = energy f u := by
  obtain ⟨d,r⟩ := (Laplacian.zero _ _ (penalty_nn f) _).mp (flat_zero f (level f))
  have p (a : State G B) : penalty f a * Complex.normSq (u a - c * ground f a) =
      penalty f a * Complex.normSq (u a) := by
    by_cases e : penalty f a = 0
    · simp [e]
    simp [ground,d a e]
  have k (a b : State G B) : Laplacian.edge (Link f) (fun x => u x - c * ground f x) a b =
      Laplacian.edge (Link f) u a b := by
    by_cases e : Link f a b
    · simp [Laplacian.edge,e,ground,r a b e]
    simp [Laplacian.edge,e]
  simp only [energy,Laplacian.energy,p,k]

variable [Nonempty V]

def residual (x : State G B) := u x - dot (ground f) u * ground f x

theorem residual_centered : centered f (residual f u) := by
  rw [centered_iff]
  change dot (ground f) (residual f u) = 0
  have a (x) : conj (ground f x) * (dot (ground f) u * ground f x) =
      dot (ground f) u * (conj (ground f x) * ground f x) := mul_left_comm ..
  unfold residual
  rw [dot]
  simp only [mul_sub,sum_sub_distrib,a,← mul_sum]
  change dot (ground f) u - dot (ground f) u * dot (ground f) (ground f) = 0
  rw [dot_self,unit,Complex.ofReal_one,mul_one,sub_self]

theorem residual_weight :
    weight (residual f u) = weight u - Complex.normSq (dot (ground f) u) := by
  unfold residual
  rw [difference,unit,mul_one,mul_comm (conj (dot (ground f) u)),
    Complex.mul_conj,Complex.ofReal_re]
  ring

theorem robust {R : ℝ} (control : ∀ v, centered f v → weight v ≤ R * energy f v)
    (P : State G B → Prop) (h : weight u = 1) :
    (chance f P - hit P u)^2 ≤ R * energy f u := by
  have z := control _ (residual_centered f u)
  rw [residual_weight,show energy f (residual f u) = energy f u from translate f u _,h] at z
  rw [← as_hit]
  linarith [test P (unit f) h]

omit [Nonempty V] [Fintype V] [DecidableEq V] in
theorem stability {n : ℕ} [NeZero n] [Fact (2 < n)] (g : Policy (Circle.graph n) B)
    (v : State (Circle.graph n) B → ℂ)
    (P : State (Circle.graph n) B → Prop) (h : weight v = 1) :
    (chance g P - hit P v)^2 ≤ Circle.resistance n * energy g v :=
  robust g v (Circle.poincare g) P h

theorem ensemble {A : Type} [Fintype A] {R : ℝ}
    (control : ∀ v, centered f v → weight v ≤ R * energy f v)
    (P : State G B → Prop) (w : A → ℝ) (nn : ∀ a, 0 ≤ w a) (one : ∑ a, w a = 1)
    (v : A → State G B → ℂ) (h : ∀ a, weight (v a) = 1) :
    (chance f P - ∑ a, w a * hit P (v a))^2 ≤ R * ∑ a, w a * energy f (v a) := by
  let x := chance f P - ∑ a, w a * hit P (v a)
  have b (a : A) : w a * (2*x*chance f P - 2*x*hit P (v a) - x^2) ≤
      R * (w a * energy f (v a)) := by
    rw [mul_left_comm R]
    exact mul_le_mul_of_nonneg_left (by
      nlinarith [robust f (v a) control P (h a),sq_nonneg (x - (chance f P-hit P (v a)))]) (nn a)
  have s := sum_le_sum (s := univ) (fun a _ => b a)
  simp only [mul_sub,mul_left_comm (w _) (2*x) (hit P _),sum_sub_distrib,← sum_mul,
    ← mul_sum,one,one_mul] at s
  unfold x at s
  linarith

end ClockNetwork.Token
