import Formal.ClockGuessState

/-!
Configuration-independent consequences of the orbit condition.
Both total energy populations must be one half at every reading.
The two complex transitions share arbitrary unit phase factors.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Resonance
open Token Circle

variable {n q : ℕ} [NeZero n] [Fact (2 < n)] [NeZero q]

open Readout
open scoped ComplexConjugate

variable (p : ℝ) (P Q : Dial n q) (e : (n:ZMod q) ≠ 0)

omit [Fact (2 < n)] in
theorem constant_sum (f : ZMod n → ℂ) (a : ∀ t, f t = f 0)
    (h : ∑ t, f t = (n:ℂ)/2) (t : ZMod n) : f t = 1/2 := by
  have k := sum_congr (s₁:=univ) rfl fun i _ => a i
  rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul] at k
  rw [a]
  apply mul_left_cancel₀ (by exact_mod_cast NeZero.ne n : (n:ℂ) ≠ 0)
  rw [← k,h]; ring

include e
theorem sums :
    (∑ t, bottom p P t) = (n:ℂ)/2 ∧ (∑ t, top P t) = (n:ℂ)/2 := by
  simp only [bottom,top,← mul_sum,sum_add_distrib,P.total,dot_self,
    (stationary e).2,(traveling false e).2,(traveling true e).2,Complex.ofReal_one]
  constructor <;> ring

variable (h : Follows (givenAt p P))
include h

theorem fixed_populations (t : ZMod n) :
    bottom p P t = 1/2 ∧ top P t = 1/2 := by
  obtain ⟨D,d,w,k⟩ := h
  have f (t) : bottom p P t = bottom p P 0 ∧ top P t = top P 0 := by
    obtain ⟨s,v⟩ := k t
    have g := population (rest n q) 1
      (by rw [Complex.ofReal_one,one_smul]; exact (stationary e).1) D d s
    have a (b : Bool) := population (travel b n q) (1+spacing n)
      (by rw [Complex.ofReal_add,Complex.ofReal_one]; exact (traveling b e).1) D d s
    have y := a false
    have z := a true
    rw [v,w,(populations p P _ e).1,(populations p P _ e).1] at g
    rw [v,w,(populations p P _ e).2.1,(populations p P _ e).2.1] at y
    rw [v,w,(populations p P _ e).2.2.1,(populations p P _ e).2.2.1] at z
    exact ⟨g,by linear_combination y + z⟩
  exact ⟨constant_sum _ (fun i => (f i).1) (sums p P e).1 t,
         constant_sum _ (fun i => (f i).2) (sums p P e).2 t⟩

theorem fair_first (t : ZMod n) : (∑ j, Q.outcome j (unscaled p P t)) = 1/n := by
  have a := given_weight p P Q t e
  rw [(fixed_populations p P e h t).1,(fixed_populations p P e h t).2] at a
  simp only [scaled_outcome,← mul_sum] at a
  rw [eq_div_iff (by exact_mod_cast NeZero.ne n),mul_comm,a]
  norm_num

theorem proportional :
    ∃ z : ZMod n → ℂ, (∀ t, z t * conj (z t) = 1) ∧ ∀ b t,
    (fraction p b:ℂ)*crossAt P b t = z t * ((fraction p b:ℂ)*crossAt P b 0) := by
  obtain ⟨D,d,w,k⟩ := h
  choose τ a using k
  refine ⟨fun t => rotation (spacing n) (τ t),fun t => rotation_unit _ _,?_⟩
  intro b t
  have z : component b (D (τ t)) = rotation (spacing n) (τ t) * component b (D 0) :=
    evolution_test b e D d (τ t)
  rw [w,a] at z
  cases b
  · rw [(populations p P _ e).2.2.2.1,(populations p P _ e).2.2.2.1] at z
    exact z
  rw [(populations p P _ e).2.2.2.2,(populations p P _ e).2.2.2.2] at z
  rw [fraction,if_pos rfl,Complex.ofReal_sub,Complex.ofReal_one]; exact z

end ClockNetwork.Resonance
