import HJGradient

/-! # The local source has a known dilation weight

The inverse of the unit-lapse first-order term is algebraic at every
positive integral gradient order. Its use does not require inverting
a divergence, choosing a Green function, or imposing a spatial gauge.
-/
noncomputable section
namespace ADM.Gradient.System
open Finset
variable {P X W : Type} [One P] [AddCommGroup W] [Module ℝ W]
variable (S : System P X W) (c : ℝ) (N : P)
set_option maxHeartbeats 700000

theorem static_phase (n : ℕ) (x : X) : S.D x (S.phase c n) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [S.phase_eq c n, map_smul]
    suffices h : S.D x (S.source 1 (S.phase c) n) = 0 by rw [h, smul_zero]
    cases n with
    | zero => exact S.static_u x
    | succ n =>
      rw [source, quad, map_sum]
      refine sum_eq_zero fun i hi => ?_
      have he := mem_antidiagonal.mp hi
      exact S.static_g x _ _ (ih _ (by omega)) (ih _ (by omega))

theorem pair_weight {i j n : ℕ} (h : i + j = n) {a b : W}
    (ha : S.E a = wt i • a) (hb : S.E b = wt j • b) :
    S.E (S.g N a b) = wt (n+1) • S.g N a b := by
  rw [S.weight_g, ha, hb, map_smul, LinearMap.smul_apply, map_smul,
    ← add_smul, ← add_smul]
  congr 1
  rw [← h]
  simp only [wt, Nat.cast_add, Nat.cast_one]
  ring

theorem source_weight_aux (p : ℕ → W) (n : ℕ)
    (h : ∀ i < n, S.E (p i) = wt i • p i) :
    S.E (S.source N p n) = wt n • S.source N p n := by
  cases n with
  | zero => simpa [wt, source] using S.weight_u N
  | succ n =>
    rw [source, quad, map_sum, Finset.smul_sum]
    refine sum_congr rfl fun i hi => ?_
    have e := mem_antidiagonal.mp hi
    exact S.pair_weight N e (h _ (by omega)) (h _ (by omega))

theorem phase_weight (n : ℕ) : S.E (S.phase c n) = wt n • S.phase c n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [S.phase_eq c n, map_smul, S.source_weight_aux 1 (S.phase c) n ih, smul_comm]

theorem source_weight (n : ℕ) :
    S.E (S.source N (S.phase c) n) = wt n • S.source N (S.phase c) n :=
  S.source_weight_aux N _ n (fun i _ => S.phase_weight c i)

theorem A_unit (a : W) : S.A c 1 a = (-c/2) • S.E a := by
  rw [A, LinearMap.smul_apply, S.dilation, smul_smul]
  congr 1
  ring

theorem A_source (n : ℕ) :
    S.A c 1 (S.source N (S.phase c) n) =
      (-(c * wt n) / 2) • S.source N (S.phase c) n := by
  rw [A_unit, S.source_weight, smul_smul]
  congr 1
  ring

#print axioms static_phase
#print axioms pair_weight
#print axioms phase_weight
#print axioms source_weight
#print axioms A_source
end ADM.Gradient.System
