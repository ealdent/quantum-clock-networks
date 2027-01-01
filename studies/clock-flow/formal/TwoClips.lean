import ClockFlow.CutoffPhase

/-! Regularizing both time translations. Only the initial vector
needs an energy bound. Do not assume the first regularized translation
leaves the other energy small. -/
noncomputable section
namespace ClockFlow.Cutoff
open Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {A U F D B V G J : E →L[ℂ] E} {s t r h p q L : ℝ}

def error (U V : E →L[ℂ] E) (x : E) := ‖U x-V x‖

structure Clip (U F D : E →L[ℂ] E) (s : ℝ) : Prop where
  unit : ‖U‖ ≤ 1
  approx : ‖F‖ ≤ 1
  pos : 0 ≤ s
  bound : ∀ x, error U F x ≤ (2+s)*‖D x‖

theorem once (p : ‖U‖ ≤ 1) (x : E) : ‖U x‖ ≤ ‖x‖ :=
  (U.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) p)

theorem gap_at (A B : E →L[ℂ] E) (x : E) :
    ‖A (B x)-B (A x)‖ ≤ gap A B*‖x‖ := (A*B-B*A).le_opNorm _

theorem exchange (g : ‖G‖ ≤ 1) (D : E →L[ℂ] E) (x : E) :
    ‖D (G x)‖ ≤ ‖D x‖ + gap D G*‖x‖ := by
  linarith [gap_at D G x,once g (D x),norm_sub_norm_le (D (G x)) (G (D x))]

theorem half (a : Clip U F D s) (b : Clip V G J t) (x : E) :
    ‖U (V x)-F (G x)‖ ≤ (2+t)*‖J x‖+(2+s)*(‖D x‖+gap D G*‖x‖) := by
  have u := (once a.unit (V x-G x)).trans (b.bound x)
  rw [map_sub] at u
  have v := (a.bound (G x)).trans (mul_le_mul_of_nonneg_left (exchange b.approx D x)
    (show 0 ≤ 2+s by linarith [a.pos]))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (U (G x)) _).trans (add_le_add u v)

def prefactor (s t : ℝ) := s*t+(2+s)*t+(2+t)*s

theorem reorder (a : Clip U F D s) (b : Clip V G J t)
    (f : Tracked A F (s*r)) (g : Tracked B G (t*r))
    (d : Tracked A D r) (j : Tracked B J r)
    (r0 : 0 ≤ r) (v : gap A B ≤ h) (x : E) (hx : ‖x‖ = 1) :
    ‖U (V x)-V (U x)‖ ≤
    2*((2+s)*‖D x‖+(2+t)*‖J x‖)+prefactor s t*r^2*h := by
  have i := norm_sub_le_norm_sub_add_norm_sub (U (V x)) (F (G x)) (V (U x))
  have m := norm_sub_le_norm_sub_add_norm_sub (F (G x)) (G (F x)) (V (U x))
  rw [norm_sub_rev (G (F x))] at m
  have n := half a b x
  have k := half b a x
  have e := gap_at F G x
  rw [hx,mul_one] at n k e
  have s0 := a.pos
  have t0 := b.pos
  have g1 := (pair f g (by positivity)).trans (mul_le_mul_of_nonneg_left v (by positivity))
  have g2 := (pair d g r0).trans (mul_le_mul_of_nonneg_left v (by positivity))
  have g3 := pair j f r0
  rw [symmetry B A] at g3
  have z := g3.trans (mul_le_mul_of_nonneg_left v (by positivity))
  unfold prefactor
  linarith only [i,m,n,k,e,g1,mul_le_mul_of_nonneg_left g2 (by positivity : 0 ≤ 2+s),
    mul_le_mul_of_nonneg_left z (by positivity : 0 ≤ 2+t)]

end ClockFlow.Cutoff
