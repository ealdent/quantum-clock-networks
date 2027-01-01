import TorusPacketObservables

/-! # Discarding the vacuum and far upper tail of a Poisson law -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Shear
open Filter
open scoped Topology BigOperators
set_option maxHeartbeats 900000

def atom (x : ℝ) (n : ℕ) := Real.exp (-x) * (x ^ n / (n.factorial : ℝ))

theorem atom_sum (x : ℝ) : HasSum (atom x) 1 := by
  have he := (NormedSpace.expSeries_div_hasSum_exp ℝ x).mul_left (Real.exp (-x))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at he
  exact he

theorem atom_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ atom x n := by
  unfold atom
  positivity

/-- Keep at least the one-particle state, even when the mean is tiny. -/
def stop (x : ℝ) : ℕ := ⌊Real.exp 1 * x⌋₊ + 2

def keep (x : ℝ) : Finset ℕ := (Finset.range (stop x)).erase 0

theorem one_mem (x : ℝ) : 1 ∈ keep x := by
  rw [keep, Finset.mem_erase, Finset.mem_range, stop]
  omega

theorem keep_bounds {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : n ∈ keep x) :
    0 < n ∧ (n : ℝ) ≤ Real.exp 1 * x + 1 := by
  rw [keep, Finset.mem_erase, Finset.mem_range, stop] at hn
  have hu : n ≤ ⌊Real.exp 1 * x⌋₊ + 1 := by omega
  refine ⟨Nat.pos_of_ne_zero hn.1, ?_⟩
  exact (Nat.cast_le.mpr hu).trans (by
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_right (Nat.floor_le (by positivity)) _)

/-- Exponential tilting by e^n sends the Poisson mean x to e*x. -/
theorem tilt {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : stop x ≤ n) :
    atom x n ≤ Real.exp (-x) * atom (Real.exp 1 * x) n := by
  have hle : Real.exp 1 * x ≤ (n : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hn
    rw [stop, Nat.cast_add, Nat.cast_ofNat] at h
    linarith [Nat.lt_floor_add_one (Real.exp 1 * x)]
  unfold atom
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rw [mul_pow, ← Real.exp_nat_mul, mul_one, mul_div_assoc,
    ← mul_assoc, ← Real.exp_add]
  exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp_iff.mpr (by linarith))

theorem discarded {x : ℝ} (hx : 0 ≤ x) :
    1 - ∑ n ∈ keep x, atom x n ≤ 2 * Real.exp (-x) := by
  have hi := (hasSum_nat_add_iff' (stop x)).mpr (atom_sum x)
  have hj := ((hasSum_nat_add_iff' (stop x)).mpr (atom_sum (Real.exp 1 * x))).mul_left
    (Real.exp (-x))
  have ht := hasSum_le (fun n => tilt hx (Nat.le_add_left _ n)) hi hj
  have hu : 0 ≤ ∑ n ∈ Finset.range (stop x), atom (Real.exp 1 * x) n :=
    Finset.sum_nonneg fun n _ => atom_nonneg (by positivity) n
  have he := Finset.sum_erase_add (Finset.range (stop x)) (atom x)
    (a := 0) (Finset.mem_range.mpr (show 0 < stop x by unfold stop; omega))
  have h0 : atom x 0 = Real.exp (-x) := by simp [atom]
  rw [h0] at he
  unfold keep
  linarith only [ht, he, mul_nonneg (Real.exp_pos (-x)).le hu]

#print axioms discarded
end ADM.Quantum.AntiWick.Infinite.Packet.Shear
