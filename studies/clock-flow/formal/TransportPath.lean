import ClockFlow.Joins

/-! Remove the predicted unitary and rescale a gap between tested
cuts to length one. The loss is then exactly the ball-path budget. -/
noncomputable section
namespace ClockFlow.Transport
open Set Module Real
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] {m a b : ℝ}

structure Prediction (F : ℝ → Frames E G m) where
  R : ℝ → G →L[ℝ] G
  B : ℝ → G →L[ℝ] G
  initial : ∀ v, R 0 v = v
  unit : ∀ t v, ‖R t v‖ = ‖v‖
  cont : Continuous R
  reverse : ∀ t u, B t u = -R t ((F t).K u)

namespace Prediction
variable {F : ℝ → Frames E G m} (P : Prediction F)

def errorPath (u : G) (t : ℝ) := P.R t ((F t).Z u)
def velocity (u : G) (t : ℝ) := P.R t ((F t).D u-(F t).K ((F t).Z u))

def regular (a b : ℝ) := ∀ t ∈ Ioo a b, HasDerivAt P.R (P.B t) t ∧
  ∀ u, HasDerivAt (fun x => (F x).Z u) ((F t).D u) t

theorem deriv (r : P.regular a b) (u : G) {t : ℝ} (h : t ∈ Ioo a b) :
    HasDerivAt (P.errorPath u) (P.velocity u t) t := by
  refine ((r t h).1.clm_apply ((r t h).2 u)).congr_deriv ?_
  rw [P.reverse,velocity,map_sub,sub_eq_add_neg,add_comm]

theorem speed (hm : 0 ≤ m) {u : G} (v : ‖u‖ = 1) (x : ℝ) :
    ‖P.velocity u x‖^2 ≤ m^2*(1-‖P.errorPath u x‖^2) := by
  have h := (F x).speed hm u
  rw [v,one_pow] at h
  rw [velocity,errorPath,P.unit,P.unit]
  exact h

def scaled (u : G) (a b x : ℝ) := P.errorPath u (a+(b-a)*x)
def rate (u : G) (a b x : ℝ) := (b-a) • P.velocity u (a+(b-a)*x)

theorem segment {S : Set ℝ} (p : Test F S) (hm : 0 ≤ m)
    (h : a < b) (r : P.regular a b) {u : G} (v : ‖u‖ = 1) :
    BallPath (P.scaled u a b) (P.rate u a b) (m*(b-a)) := by
  constructor
  · have c : Continuous (P.errorPath u) := P.cont.clm_apply (p.cont u)
    exact (c.comp (by fun_prop : Continuous (fun x => a+(b-a)*x))).continuousOn
  · intro x hx
    have e : a+(b-a)*x ∈ Ioo a b := by constructor <;> nlinarith [hx.1,hx.2]
    have l : HasDerivAt (fun x => a+(b-a)*x) (b-a) x := by
      simpa using ((hasDerivAt_id' x).const_mul (b-a)).const_add a
    exact (P.deriv r u e).scomp x l
  · intro x _
    rw [scaled,errorPath,P.unit,← v]
    exact (F _).visible.contraction u
  · intro x _
    rw [rate,norm_smul,mul_pow,norm_eq_abs,sq_abs,mul_pow,scaled,mul_comm (m^2),mul_assoc]
    exact mul_le_mul_of_nonneg_left (P.speed hm v _) (sq_nonneg _)

end Prediction
end ClockFlow.Transport
