import Formal.ClockFiniteDialCancel

/-!
Carathéodory compression gives at most twice as many real coordinates
as frequencies, plus one sample. Positive weights suffice and the
chosen samples stay within the original time window.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.FiniteDial
open Readout Resonance Register Offset Apparatus Grouped

variable {G : Type} [Fintype G] (ω : G → ℝ)

structure Sample (ω : G → ℝ) (A : Type) [Fintype A] where
  time : A → ℝ
  distinct : Function.Injective time
  prob : A → ℝ
  positive : ∀ i, 0 < prob i
  total : ∑ i, prob i = 1
  window : ∀ i, time i ∈ Set.Icc 0 (length ω univ)
  zero : ∀ g, ∑ i, (prob i:ℂ) * rotation (ω g) (time i) = 0

theorem compress (h : ∀ g, ω g ≠ 0) :
    ∃ (A : Type) (_ : Fintype A), Nonempty (Sample ω A) ∧ Fintype.card A ≤ 2*Fintype.card G+1 := by
  obtain ⟨A,f,z,p,d,c,q,t,b⟩ := eq_pos_convex_span_of_mem_convexHull (origin ω h)
  have a (i : A) : ∃ r ∈ Set.Icc 0 (length ω univ), point ω r = z i :=
    d (Set.mem_range_self i)
  choose r l e using a
  refine ⟨A,f,⟨r,?_,p,q,t,l,?_⟩,?_⟩
  · intro i j a
    exact c.injective ((e i).symm.trans ((congrArg (point ω) a).trans (e j)))
  · intro g
    have y := congrFun b g
    simp only [sum_apply,Pi.smul_apply,Complex.real_smul,Pi.zero_apply,← e] at y
    exact y
  have j := c.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  rw [Module.finrank_pi_fintype ℝ (M:=fun _ : G => ℂ)] at j
  simpa [Complex.finrank_real_complex,mul_comm] using j

end ClockNetwork.FiniteDial
