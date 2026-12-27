import Formal.ClockInvariantGuess

/-!
Encode a relative offset in the phase between complementary
energy pairs. Reading both banks separately gives this offset
exactly, with each individual answer still uniform.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Register
open Readout Resonance

variable {X : Type} [Fintype X] {d : ℕ} [NeZero d]

open scoped ComplexConjugate

variable (A B : Family (ZMod d) X) (s t j : ZMod d)

def shifted (B : Family (ZMod d) X) (s : ZMod d) : Family (ZMod d) X where
  vec t := B.vec (t-s)
  orth i j := by simp only [B.orth,sub_left_inj]

def rephased (B : Family (ZMod d) X) (s : ZMod d) : Family (ZMod d) X where
  vec i := phase false (s*i) • B.vec i
  orth i j := by
    change dot (fun x => phase false (s*i)*B.vec i x)
      (fun x => phase false (s*j)*B.vec j x) = _
    rw [scaled_dot,← dual,scaled_dot,B.orth]
    by_cases p : i = j
    · subst i; simp [phase_norm]
    simp [Ne.symm p,p]

theorem translate (k : ZMod d) :
    (inverse (rephased B s)).vec k = (shifted (inverse B) s).vec k := by
  funext x
  refine sum_congr rfl fun i _ => ?_
  change four (-k) i * (phase false (s*i)*B.vec i x) = four (-(k-s)) i * B.vec i x
  rw [four,four,neg_sub,sub_eq_add_neg,add_mul,phase_add]
  ring

def offsets (A B : Family (ZMod d) X) := direct (togetherFamily A B)

theorem offset_wave : (offsets A B).vec s = shared A (rephased B s) := by
  funext z
  refine sum_congr rfl fun i _ => ?_
  change four s i * (A.vec i z.1*B.vec i z.2) =
    amp d * (A.vec i z.1*(phase false (s*i)*B.vec i z.2))
  rw [four]; ring

theorem offset_zero : (offsets A B).vec 0 = shared A B := by
  funext z
  refine sum_congr rfl fun i _ => ?_
  rw [four,zero_mul,phase_zero,mul_one]

theorem offset_decomposition :
    (offsets A B).vec s = shared (direct A) (shifted (inverse B) s) := by
  rw [offset_wave,← time_decomposition A (rephased B s)]
  funext z
  refine sum_congr rfl fun i _ => ?_
  change amp d * ((direct A).vec i z.1 * (inverse (rephased B s)).vec i z.2) = _
  rw [translate]; rfl

theorem offset_post (x y : X) :
    (direct A).detector.post t (Function.curry ((offsets A B).vec s)) x y =
      1/(d:ℂ) * projector ((inverse B).vec (t-s)) ((inverse B).vec (t-s)) x y := by
  rw [offset_decomposition,post_matrix]; rfl

theorem offset_law :
    (inverse B).detector.outcome j
      ((direct A).detector.post t (Function.curry ((offsets A B).vec s))) =
      if t-j = s then 1/(d:ℂ) else 0 := by
  let R := projector ((inverse B).vec (t-s)) ((inverse B).vec (t-s))
  have p : (direct A).detector.post t (Function.curry ((offsets A B).vec s)) =
      fun x y => (1/(d:ℂ))*R x y + 0*R x y := by
    funext x y
    rw [offset_post,zero_mul,add_zero]
  rw [p,Meter.outcome_linear,zero_mul,add_zero]
  unfold R
  rw [Meter.pure,Family.reads_basis]
  have e : t-s = j ↔ t-j = s := by rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add,add_comm j s]
  simp only [e,mul_ite,mul_one,mul_zero]

end ClockNetwork.Register
