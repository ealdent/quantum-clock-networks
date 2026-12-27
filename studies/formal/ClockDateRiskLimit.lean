import Formal.ClockDateRiskInterval

/-!
A relative asymptotic law with no uniform bound on the ambient dimension, rank or number of dates. Positive ordered projector overlap tends to zero. The optimum divided by the ordered overlap in state units tends to one quarter after the rank normalization.
-/
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.DateRisk
open Readout Resonance Register Offset Apparatus Grouped

open EnergyShell BinaryStates BinaryPurity Selection Witness
open BinarySign (op mat)
open scoped ComplexConjugate ComplexOrder MatrixOrder
variable {Z I : Type} [Fintype Z] [Fintype I] {P U : I → Mat Z}
variable {A B H ρ σ : Mat Z} {i j : I} {T : Operator Z}
variable {c : ℝ} {M : I → Operator Z}
open DateReader
variable {f g : ℝ → ℝ} {x y η : ℝ} {R K : Mat Z}

open Filter Topology

theorem ratio {a b t : ℝ} (p : 0 < a)
    (v : a / denom t ≤ b) (w : b ≤ a / denom (-t)) :
    1/denom t ≤ b/a ∧ b/a ≤ 1/denom (-t) := by
  rw [le_div_iff₀ p,div_le_iff₀ p,div_mul_eq_mul_div,div_mul_eq_mul_div,
    one_mul]
  exact ⟨v,w⟩

theorem squeeze {D V : ℕ → ℝ} (e : Tendsto D atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, 1/denom (D n) ≤ V n ∧ V n ≤ 1/denom (-D n)) :
    Tendsto V atTop (𝓝 (1/4)) := by
  have t : Continuous (fun x : ℝ => 1/denom x) := by
    exact continuous_const.div (by unfold denom;fun_prop) fun x => (bounds x).ne'
  have z : 1 / denom 0 = 1/4 := by norm_num [denom]
  have k := (t.tendsto 0).comp e
  have g := (t.tendsto 0).comp (show Tendsto (fun n => -D n) atTop (𝓝 0) by simpa using e.neg)
  rw [← z]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' k g (h.mono fun _ h => h.1)
    (h.mono fun _ h => h.2)

theorem limit {X J : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Fintype (J n)]
    (C : ℕ → ℝ) (V : (n : ℕ) → J n → Mat (X n)) (o : ∀ n, J n)
    (L : (n : ℕ) → (J n → Operator (X n)) → Prop)
    (q : ∀ n i, State (V n i)) (v : ∀ n i, Flat (C n) (V n i))
    (p : ∀ n, 0 < C n) (b : ∀ n, L n (reader (C n) (V n) (o n)))
    (u : ∀ᶠ n in atTop, 0 < TickLimit.cross (V n))
    (w : Tendsto (fun n => C n ^ 2 * TickLimit.cross (V n)) atTop (𝓝 0)) :
    Tendsto (fun n => best (V n) (L n) / value (C n) (V n)) atTop (𝓝 (1/4)) := by
  let D := fun n => Real.sqrt (C n ^ 2 * TickLimit.cross (V n))
  have e : Tendsto D atTop (𝓝 0) := by simpa only [Real.sqrt_zero] using w.sqrt
  apply squeeze e
  filter_upwards [u] with n t
  have h : C n ^ 2 * TickLimit.cross (V n) ≤ D n ^ 2 :=
    (Real.sq_sqrt (mul_nonneg (sq_nonneg (C n)) t.le)).symm.le
  obtain ⟨a,r,s⟩ := interval (p n) (q n) (v n) (Real.sqrt_nonneg _) h (o n) (L:=L n) (b n)
  exact ratio (show 0 < value (C n) (V n) from mul_pos (p n) t) a (r.trans s)

end ClockNetwork.DateRisk
