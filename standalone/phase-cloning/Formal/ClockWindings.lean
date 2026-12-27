import Formal.ClockModeOrbit

/-!
Opposite windings have the same positive energy gap and are
orthogonal, including at odd lengths. Each is separately visible
in the conditional density matrix.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate
open Readout

theorem phase_diff : phase false (1:ZMod n) ≠ phase true (1:ZMod n) := by
  intro k
  have d := congrArg Complex.im k
  rw [← Bool.not_false,phase_conj,Complex.conj_im] at d
  linarith [forward_im (n:=n)]

variable (b : Bool)

theorem phase_distinct : phase b (1:ZMod n) ≠ phase (!b) (1:ZMod n) := by
  cases b
  · exact phase_diff
  exact Ne.symm phase_diff

omit [Fact (2 < n)] in
theorem rotation_sum (F : ZMod n → ℂ) (a c : ℂ) (p : a ≠ c)
    (h : ∀ t, a * F (t+1) = c * F t) : ∑ t, F t = 0 := by
  have k := sum_congr (s₁:=univ) rfl fun i _ => h i
  have z : ∑ t, F (t+1) = ∑ t, F t := Equiv.sum_comp (Equiv.addRight 1) F
  rw [← mul_sum,← mul_sum,z] at k
  exact (mul_eq_zero.mp (show (a-c) * ∑ t, F t = 0 by rw [sub_mul,k,sub_self])).resolve_left
    (sub_ne_zero.mpr p)

variable (e : (n:ZMod q) ≠ 0)
include e

theorem turns (t : ZMod n) :
    phase b (1:ZMod n) * reduced (t+1) (travel b n q) (travel (!b) n q) =
      phase (!b) (1:ZMod n) * reduced t (travel b n q) (travel (!b) n q) := by
  simp only [travel,reading _ e,mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun a _ => ?_
  simp only [pattern,tone,phase_add,map_mul]
  linear_combination (↑(scale n q):ℂ) * conj (↑(scale n q):ℂ) *
    conj (phase b t) * phase (!b) t * phase (!b) (1:ZMod n) *
    (profile n (baseRate n) a : ℂ) * conj (profile n (baseRate n) a : ℂ) * phase_norm b (1:ZMod n)

theorem opposite : dot (travel b n q) (travel (!b) n q) = 0 := by
  unfold travel
  rw [complete e]
  exact rotation_sum _ _ _ (phase_distinct b) (turns b e)

theorem readable (t : ZMod n) :
    element (rest n q) (travel b n q) (conditioned b q t) = relative b t / 2 :=
  read_coherence (modes b e) (relative b t)

theorem separate (t : ZMod n) :
    element (rest n q) (travel (!b) n q) (conditioned b q t) = 0 :=
  no_coherence _ (modes b e) _ (orthogonal (!b) e) (opposite b e)

theorem evolution_test (D : ℝ → Twin (Basis n q)) (d : Solves D) (τ : ℝ) :
    element (rest n q) (travel b n q) (D τ) =
    rotation (spacing n) τ * element (rest n q) (travel b n q) (D 0) := by
  have p := same_rate (rest n q) (travel b n q) D d 1 (1+spacing n)
    (by rw [Complex.ofReal_one,one_smul]; exact (stationary e).1)
    (by rw [Complex.ofReal_add,Complex.ofReal_one]; exact (traveling b e).1) τ
  rwa [add_sub_cancel_left] at p

end ClockNetwork.Resonance
