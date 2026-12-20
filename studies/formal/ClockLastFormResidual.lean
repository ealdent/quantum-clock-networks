import Formal.ClockLastFormInvariants

/-!
Normalize the part of the first return orthogonal to the initial run. The extra mode is occupied whenever the endpoint product is nonreal.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.LastForm
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection SignWindow RayFrame
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate Matrix
variable {X : Type} [Fintype X] {U : Mat X} {x y : X → ℂ}
variable {a b : ℝ} {z w : ℂ} {n m i j k t d : ℕ}
variable {f g : ℕ → X → ℂ} {c : ℕ → ℂ}
open SignWindow (lag)
open LateSign (triangle echo)
open LastWindow (Gap Delayed Witness Coordinates)
open LateSign (peak stay leak)
variable {l s : ℕ}
open LateSign (Space ket step start orbit extra)
open LastWindow (adjust adjusted Split)
open FrameShell (Iso)
variable {Y Z : Type} [Fintype Y] [Fintype Z]
variable {V : Mat Y} {W : Mat Z} {v : Y → ℂ} {q : ℂ}

def residual (f : ℕ → X → ℂ) (t : ℕ) (a b : ℝ) :=
  (b:ℂ)⁻¹ • (f t - (a:ℂ) • f 0)

theorem interior (c : Coordinates f n w a b z) (e : (triangle f (n+1) (n+1)).im ≠ 0) :
    0 < a ∧ 0 < b ∧ 0 < LastSignal.radius (n+2) a := by
  have p : 0 < LastSignal.radius (n+2) a := (abs_pos.mpr e).trans_le (LastSignal.envelope c)
  have h := c.nonneg
  have k := c.law.leak
  refine ⟨?_,?_,p⟩
  · rcases h.eq_or_lt with l|l
    · rw [LastSignal.radius,← l,zero_pow (by omega : n+2 ≠ 0),mul_zero] at p
      exact (lt_irrefl _ p).elim
    exact l
  rcases k.eq_or_lt with l|l
  · rw [LastSignal.radius,show 1-a^2=b^2 by linarith [c.law.norm],← l] at p
    norm_num at p
  exact l

omit [Fintype X] in
theorem expand (f : ℕ → X → ℂ) (t : ℕ) (a : ℝ) (p : 0 < b) :
    (a:ℂ) • f 0 + (b:ℂ) • residual f t a b = f t := by
  rw [residual,smul_smul,mul_inv_cancel₀ (by exact_mod_cast p.ne'),one_smul,add_sub_cancel]

theorem orthogonal (u : Orbit f) (c : Split f t a b z) (h : i < t) :
    dot (f i) (residual f t a b) = 0 := by
  rw [residual,dot_scale_r,dot_sub_r,dot_scale_r]
  rcases Nat.eq_zero_or_pos i with rfl|v
  · rw [show dot (f 0) (f t) = _ from c.echo,u.normal,mul_one,sub_self,mul_zero]
  rw [LastWindow.quiet u c.gap h (by omega),← dual,LastWindow.quiet u c.gap v
    (by omega),map_zero,mul_zero,sub_zero,mul_zero]

theorem normalized (u : Orbit f) (c : Split f t a b z) (p : 0 < b) (r : 0 < t) :
    dot (residual f t a b) (residual f t a b) = 1 := by
  have k : (b:ℂ)^2 = 1 - (a:ℂ)^2 := by
    exact_mod_cast (show b^2=1-a^2 by linarith [c.norm])
  have l : (b:ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have h : dot (f t) (residual f t a b) = (b:ℂ) := by
    rw [residual,dot_scale_r,dot_sub_r,u.normal,dot_scale_r,← dual,
      show dot (f 0) (f t) = _ from c.echo,Complex.conj_ofReal,← pow_two,← k]
    field_simp
  rw [residual,dot_scale_l,dot_sub_l,dot_scale_l,← residual,orthogonal u c r,h,
    mul_zero,sub_zero,map_inv₀,Complex.conj_ofReal,inv_mul_cancel₀ l]

end ClockNetwork.LastForm
