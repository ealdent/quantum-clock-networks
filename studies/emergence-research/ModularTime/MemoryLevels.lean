import ModularTime.ShiftOptimum

/-! A qubit of fixed gap and n+1 occupied energies on the controlled
side. The upper reference weight is q. Sort energies increasingly,
inserting a zero-coherence block across each gap between chains. -/
namespace ModularTime.Coordination
open Real Finset
noncomputable section

structure ProductLaw (n : ℕ) where
  p : ℕ → ℝ
  q : ℝ
  occupied : ∀ i ∈ range (n+1), 0 < p i
  unit : ∑ i ∈ range (n+1), p i = 1
  lo : 0 < q
  hi : q < 1

variable {n i : ℕ}

namespace ProductLaw
variable (ρ : ProductLaw n)
def A (i : ℕ) := ρ.p i * ρ.q
def B (i : ℕ) := ρ.p (i+1) * (1-ρ.q)
def R := ρ.p n * ρ.q
def S := ρ.p 0 * (1-ρ.q)

theorem R0 : 0 < ρ.R := mul_pos (ρ.occupied n (by simp)) ρ.lo
theorem S0 : 0 < ρ.S := mul_pos (ρ.occupied 0 (by simp)) (sub_pos.mpr ρ.hi)
theorem A0 (h : i ∈ range n) : 0 < ρ.A i :=
  mul_pos (ρ.occupied i (Path.edge_members h).1) ρ.lo
theorem B0 (h : i ∈ range n) : 0 < ρ.B i :=
  mul_pos (ρ.occupied (i+1) (Path.edge_members h).2) (sub_pos.mpr ρ.hi)

theorem unit_blocks : ρ.R + ρ.S + ∑ i ∈ range n, (ρ.A i+ρ.B i) = 1 := by
  unfold R S A B
  rw [sum_add_distrib,← sum_mul,← sum_mul]
  have a := ρ.unit
  have b := ρ.unit
  rw [sum_range_succ] at a
  rw [sum_range_succ'] at b
  linear_combination ρ.q*a + (1-ρ.q)*b

theorem overlap : ∑ i ∈ range n, 2*exp (center (ρ.A i) (ρ.B i)) ≤ Path.root n := by
  have z : ∀ i ∈ range n, 2*exp (center (ρ.A i) (ρ.B i)) ≤
      √(ρ.p i)*√(ρ.p (i+1)) := by
    intro i hi
    have a := (ρ.occupied _ (Path.edge_members hi).1).le
    have b := (ρ.occupied _ (Path.edge_members hi).2).le
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,geometric (ρ.A0 hi) (ρ.B0 hi),mul_pow,sq_sqrt a,sq_sqrt b]
    unfold A B
    nlinarith only [mul_nonneg (mul_nonneg a b) (sq_nonneg (2*ρ.q-1))]
  have e := Path.path_ceiling n (fun i => √(ρ.p i))
  have r : ∑ i ∈ range (n+1), (√(ρ.p i))^2 = ∑ i ∈ range (n+1), ρ.p i :=
    sum_congr rfl (fun i hi => sq_sqrt (ρ.occupied i hi).le)
  rw [r, ρ.unit, mul_one] at e
  exact (sum_le_sum z).trans e

end ProductLaw

def finiteZ (n : ℕ) (t : ℝ) :=
  Path.root n*(cosh t-sinh t/t)+sinh t/t

theorem reduction {t : ℝ} (ht : 0 < t) : 0 ≤ cosh t - sinh t/t := by
  linarith [half ht,one_le_cosh t]

theorem finiteZ_pos {t : ℝ} (hn : 0 < n) (ht : 0 < t) : 0 < finiteZ n t :=
  add_pos_of_nonneg_of_pos (mul_nonneg (Path.root_pos hn).le (reduction ht))
    (div_pos (sinh_pos_iff.mpr ht) ht)

theorem ProductLaw.finite_bound (ρ : ProductLaw n) {t : ℝ} (ht : 0 < t) :
    ρ.R+ρ.S+∑ i ∈ range n, peak (ρ.A i) (ρ.B i) t ≤ finiteZ n t := by
  have h := sum_le_sum (s := range n) (fun i hi => peak_bound (ρ.A0 hi) (ρ.B0 hi) ht)
  rw [sum_add_distrib,← sum_mul,← sum_mul] at h
  have a := mul_le_mul_of_nonneg_right ρ.overlap (reduction ht)
  have b := mul_le_mul_of_nonneg_left ((one_le_div ht).mpr (self_le_sinh_iff.mpr ht.le))
    (add_pos ρ.R0 ρ.S0).le
  unfold finiteZ
  linarith only [h,a,b,congrArg (fun x => x*(sinh t/t)) ρ.unit_blocks]

end
end ModularTime.Coordination
