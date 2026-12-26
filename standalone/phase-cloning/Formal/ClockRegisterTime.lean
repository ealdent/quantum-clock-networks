import Formal.ClockRegisterEvolution

/-!
Fix time units by the physical excitation gap. On the right
the phase is negative and on the left positive, since the
excitation counts there are complementary.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate
open Real

def interval (δ : ℝ) (d : ℕ) := 2*π/((d:ℝ)*δ)
def tick (δ : ℝ) (t : ZMod d) := t.val*interval δ d

variable (δ : ℝ)
theorem interval_pos (h : 0 < δ) : 0 < interval δ d :=
  div_pos (by positivity) (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)) h)

theorem frequencies (a b τ : ℝ) :
    rotation (a+b) τ = rotation a τ * rotation b τ := by
  rw [rotation,add_mul,Complex.ofReal_add,add_mul,Complex.exp_add]; rfl

theorem increments (a : ℝ) (t : ZMod d) (p : rotation a (tick δ t) = phase false t) (m : ℕ) :
    rotation (↑m*a) (tick δ t) = phase false (t*(m:ZMod d)) := by
  induction m with
  | zero => simp [rotation,phase_zero]
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul,frequencies,ih,p,Nat.cast_succ,mul_add,mul_one,phase_add]

variable (t : ZMod d) (h : 0 < δ)
include h

theorem fundamental : rotation δ (tick δ t) = phase false t := by
  have z : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have g : δ*tick δ t = 2*π*(t.val/(d:ℝ)) := by
    unfold tick interval
    field_simp
  rw [rotation,g,exponential]

theorem advance (k : ZMod d) :
    rotation (k.val*δ) (tick δ t) = phase false (t*k) := by
  simpa only [ZMod.natCast_zmod_val] using increments δ δ t (fundamental δ t h) k.val

theorem right_sample (B : Family (ZMod d) X) :
    pathAt B (level δ) (tick δ t) =
      rotation (-↑(d-1)) (tick δ t) • (inverse B).vec t := by
  funext x
  change (∑ k, amp d * rotation (-(level δ k)) (tick δ t) * B.vec k x) =
    rotation (-↑(d-1)) (tick δ t) * ∑ k, four (-t) k * B.vec k x
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [level,neg_add,frequencies,← flip_time (k.val*δ),advance δ t h,four,neg_mul,phase_neg]
  ring

theorem left_sample (B : Family (ZMod d) X) :
    pathAt B (fun k => total d δ - level δ k) (tick δ t) =
      rotation (↑(d-1)-total d δ) (tick δ t) • (direct B).vec t := by
  funext x
  change (∑ k, amp d * rotation (-(total d δ - level δ k)) (tick δ t) * B.vec k x) =
    rotation (↑(d-1)-total d δ) (tick δ t) * ∑ k, four t k * B.vec k x
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [show -(total d δ-level δ k) = (↑(d-1)-total d δ) + k.val*δ by rw [level]; ring,
    frequencies,advance δ t h,four]
  ring

omit h [Fintype X] in
theorem same_projector (a τ : ℝ) (v : X → ℂ) :
    projector (rotation a τ • v) (rotation a τ • v) = projector v v := by
  funext x y
  rw [projector,projector,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,map_mul]
  linear_combination v x * conj (v y) * rotation_unit a τ

end ClockNetwork.Register
