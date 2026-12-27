import Formal.ClockWindings

/-!
Forget which of the two conjugate stationary states was prepared.
The whole snapshot distribution is independent of the mixture.
The two conditional mode coherences separately retain their signs.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open scoped ComplexConjugate

def blended (p : ℝ) (q : ℕ) (t : ZMod n) : Twin (Basis n q) :=
  fun x y => p*conditioned false q t x y + (1-(p:ℂ))*conditioned true q t x y

def fraction (p : ℝ) (b : Bool) := if b then 1-p else p
def component (b : Bool) (D : Twin (Basis n q)) :=
  element (rest n q) (travel b n q) D

variable (p : ℝ) (b : Bool) (t : ZMod n) (e : (n:ZMod q) ≠ 0)
include e

omit [NeZero q] in
theorem mixed_picture (x y : Basis n q) :
    p * Complex.normSq (joint false n q x y) + (1-p) * Complex.normSq (joint true n q x y)
    = Complex.normSq (joint false n q x y) := by
  rw [← Bool.not_false,same_picture false x y e]
  ring

theorem mixed_density (x y : Basis n q) :
    (n:ℂ) * (p * block t (joint false n q) x y + (1-(p:ℂ))*block t (joint true n q) x y)
    = blended p q t x y := by
  rw [blended,← coherence t false e,← coherence t true e]; ring

theorem mixed_element :
    component b (blended p q t) = (fraction p b:ℂ) * (relative b t / 2) := by
  unfold component blended
  rw [pair_element]
  cases b
  · have d := separate true e t
    rw [Bool.not_true] at d
    rw [readable false e,d,mul_zero,add_zero]
    rfl
  have d := separate false e t
  rw [Bool.not_false] at d
  rw [readable true e,d,mul_zero,zero_add,fraction,if_pos rfl,Complex.ofReal_sub,Complex.ofReal_one]

omit e [NeZero q] in
theorem relative_pos : relative b (0:ZMod n) ≠ 0 := by
  rw [relative,phase_zero,mul_one]
  exact Complex.ofReal_ne_zero.mpr amplitude_pos.ne'

theorem samples_follow :
    Follows (conditioned (n:=n) b q) := by
  refine ⟨orbit b n q,evolution b e,?_,fun z => ⟨instant b z,sampling b z⟩⟩
  have a : instant b (0:ZMod n) = 0 := by simp [instant]
  rw [← a,sampling]

theorem only_phase (D : ℝ → Twin (Basis n q)) (d : Solves D)
    (a : D 0 = blended p q 0) (s : ℝ) (k : D s = blended p q t)
    (u : fraction p b ≠ 0) : phase b t = rotation (spacing n) s := by
  have h : component b (D s) = rotation (spacing n) s * component b (D 0) :=
    evolution_test b e D d s
  rw [k,a,mixed_element p b _ e,mixed_element p b _ e] at h
  have w := relative_pos (n:=n) b
  have g : relative b t = relative b (0:ZMod n) * phase b t := by
    rw [← phase_law,zero_add]
  rw [g] at h
  apply mul_left_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr u) w)
  linear_combination 2 * h

theorem oriented_iff :
    Follows (blended (n:=n) p q) ↔ p = 0 ∨ p = 1 := by
  constructor
  · rintro ⟨D,d,a,k⟩
    by_contra! h
    obtain ⟨s,g⟩ := k 1
    have f := only_phase p false _ e D d a s g h.1
    have r := only_phase p true _ e D d a s g (sub_ne_zero.mpr (Ne.symm h.2))
    exact phase_diff (f.trans r.symm)
  rintro (rfl|rfl)
  · have k : blended (n:=n) 0 q = conditioned true q := by
      funext t x y; simp [blended]
    rw [k]; exact samples_follow true e
  have k : blended (n:=n) 1 q = conditioned false q := by
    funext t x y; simp [blended]
  rw [k]; exact samples_follow false e

end ClockNetwork.Resonance
