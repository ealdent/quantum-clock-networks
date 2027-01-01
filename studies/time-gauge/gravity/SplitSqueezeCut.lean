import SplitSqueezeCutBase

/-! # Exact squeezed powers on the original common occupation cutoff -/
noncomputable section
namespace ADM.Split.Squeeze
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 850000
set_option maxRecDepth 3000
open SplitADM Repeat FlatPair
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

open FiniteCut
variable {j k : ℕ} {v : Repeat.State}

private theorem vacuum_seed (j : ℕ) : (1 : Repeat.State).support ⊆ seed j := by
  intro m hm
  by_cases he : m = 0
  · rw [he]; exact mem_insert_self _ _
  exact (MvPolynomial.mem_support_iff.mp hm (by simp [MvPolynomial.coeff_one, Ne.symm he])).elim

/-- Squeezing changes coefficients, and the affine expansion only deletes
letters. A single normal costs at most ten ordinary field applications. -/
theorem power_reach (hv : v.support ⊆ seed j) (d r : ℝ) (k : ℕ) :
    ((op (W.index j) d r ^ k) v).support ⊆ reach (Fock (W.index j)) (seed j) (10*k) := by
  induction k with
  | zero => simpa only [pow_zero, Module.End.one_apply, Nat.mul_zero, reach] using hv
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, Nat.mul_succ]
    have he : op (W.index j) d r =
        (squeezedChart d r (grid (W.index j) (normal 1))).wick (Fock (W.index j)) :=
      squeezedChart_wick d r _
    rw [he] at ih ⊢
    exact block_support _ ih _ (squeezedChart_degree d r (normal_degree _))

theorem power_support (hv : v.support ⊆ seed j) (hk : 10*k ≤ j) (d r : ℝ) :
    ((op (W.index j) d r ^ k) v).support ⊆ cutoff j :=
  (power_reach hv d r k).trans (reach_cutoff hk)

/-- The cap agrees through every admissible power, even if the two real
width parameters are chosen after fixing the grid. -/
theorem capped_power (hv : v.support ⊆ seed j) (hk : 10*k ≤ j) (d r : ℝ) :
    (capped j d r ^ k) (Finite.embed v) = Finite.embed ((op (W.index j) d r ^ k) v) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, ContinuousLinearMap.one_apply, Module.End.one_apply]
  | succ k ih =>
    have hk' : 10*k ≤ j := by omega
    have hs := power_support hv hk d r
    rw [pow_succ', Module.End.mul_apply] at hs
    rw [pow_succ', ContinuousLinearMap.mul_apply, ih hk', capped_test,
      compress_on (power_support hv hk' d r) hs, pow_succ', Module.End.mul_apply]

theorem eventually_capped_power (v : Repeat.State) (k : ℕ) :
    ∀ᶠ j in atTop, ∀ d r : ℝ,
      (capped j d r ^ k) (Finite.embed v) = Finite.embed ((op (W.index j) d r ^ k) v) := by
  filter_upwards [eventually_ge_atTop (threshold v), eventually_ge_atTop (10*k)] with j hv hk
  exact capped_power (seed_support hv) hk

theorem capped_vacuum_power (hk : 10*k ≤ j) (d r : ℝ) :
    (capped j d r ^ k) (Finite.embed 1) = Finite.embed ((op (W.index j) d r ^ k) 1) :=
  capped_power (vacuum_seed j) hk d r

theorem capped_vacuum (hj : 10 ≤ j) (d r : ℝ) :
    capped j d r (Finite.embed 1) = Finite.embed (state (W.index j) d r) := by
  simpa only [pow_one, op_vacuum] using capped_vacuum_power (k := 1) hj d r

theorem capped_sq (hj : 20 ≤ j) (d r : ℝ) :
    (capped j d r ^ 2) (Finite.embed 1) =
      Finite.embed (op (W.index j) d r (state (W.index j) d r)) := by
  have h := capped_vacuum_power (k := 2) hj d r
  rwa [pow_two (op _ _ _), Module.End.mul_apply, op_vacuum] at h

theorem capped_twice (hj : 20 ≤ j) (d r : ℝ) :
    capped j d r (capped j d r (Finite.embed 1)) =
      Finite.embed (op (W.index j) d r (state (W.index j) d r)) := by
  simpa only [pow_two, ContinuousLinearMap.mul_apply] using capped_sq hj d r

theorem eventually_capped :
    ∀ᶠ j in atTop, ∀ d r : ℝ,
      capped j d r (Finite.embed 1) = Finite.embed (state (W.index j) d r) ∧
      capped j d r (capped j d r (Finite.embed 1)) =
        Finite.embed (op (W.index j) d r (state (W.index j) d r)) :=
  (eventually_ge_atTop 20).mono fun _ hj d r =>
    ⟨capped_vacuum (by omega) d r, capped_twice hj d r⟩

/-- The two powers have independent reach budgets on opposite sides of
the Gram pairing. In particular, j ≥ 20 suffices through the fourth moment. -/
theorem capped_gram {p q : ℕ} (hp : 10*p ≤ j) (hq : 10*q ≤ j) (d r : ℝ) :
    ⟪(capped j d r ^ p) (Finite.embed 1), (capped j d r ^ q) (Finite.embed 1)⟫_ℂ =
      Grid.gram ((op (W.index j) d r ^ p) 1) ((op (W.index j) d r ^ q) 1) := by
  rw [capped_vacuum_power hp, capped_vacuum_power hq, Finite.realizes.inner]

#print axioms power_reach
#print axioms power_support
#print axioms capped_power
#print axioms eventually_capped_power
#print axioms capped_vacuum_power
#print axioms capped_vacuum
#print axioms capped_sq
#print axioms capped_twice
#print axioms eventually_capped
#print axioms capped_gram

end ADM.Split.Squeeze
