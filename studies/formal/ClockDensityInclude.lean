import Formal.ClockDensitySeparated

/-!
Every recurring scalar curve can be sampled at a chosen finite
pattern of interior values. The joint rule is fixed before a trial.
Prescribing the values does not prescribe which time will be drawn.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.Density
open Readout Resonance Register Offset Apparatus Grouped

open FiniteDial Spectrum
variable {A : Type} [Fintype A] {a : ℝ} {n : ℕ} [NeZero n]

def Contains (R : Rule levels a A) (r : Fin n → ℝ) (T d : ℝ) (f : ℝ → ℝ) :=
  ∃ x : Fin n → A, (∀ i, T < R.time (x i)) ∧
    (∀ i j, i < j → R.time (x i) + d < R.time (x j)) ∧
    (∀ i, 1/(745*(n:ℝ)) ≤ R.prob (x i)) ∧ ∀ i, f (R.time (x i)) = r i

theorem include_readings (h : a ≠ 0) {f : ℝ → ℝ} (s : Repeats f)
    (r : Fin n → ℝ) (p : ∀ i, r i ∈ Set.Ioo (0:ℝ) 1) (T : ℝ) {d : ℝ} (g : 0 ≤ d) :
    ∃ (J : Type) (_ : Fintype J) (R : Rule levels a J),
      Fintype.card J ≤ 745*n ∧ Function.Injective R.time ∧ Contains R r T d f := by
  obtain ⟨A,k,R,z,l,j,w,v,y⟩ := anchor h
  obtain ⟨τ,u,b,q⟩ := s.finite r p T (add_nonneg g (reserve_nn a))
  have e (i m : Fin n) (x : i < m) := b i m x
  have t (i m : Fin n) (x : i < m) : τ i + reserve a < τ m := by linarith [e i m x]
  have m := landing R τ z w v
  refine ⟨Fin n × A,_,mixture R τ,?_,distinct R τ h j y t,
    fun i => (i,z),?_,?_,fun i => (m i).2,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin,mul_comm]
    exact Nat.mul_le_mul_right n l
  · intro i
    rw [(m i).1]
    exact u i
  · intro i b x
    rw [(m i).1,(m b).1]
    linarith [e i b x,reserve_nn a]
  intro i
  rw [(m i).1]
  exact q i

end ClockNetwork.Density
