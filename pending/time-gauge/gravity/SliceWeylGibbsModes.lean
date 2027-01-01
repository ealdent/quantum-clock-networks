import SliceWeylLow

/-! # One-particle Gibbs sum over the two signed lattice polarizations -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Thermal
open Finset Filter WaveSharp
open Scalar (omega)
open scoped Topology
set_option maxHeartbeats 500000

/-- The coordinate majorant is a two-sided geometric progression. -/
private theorem coordinate {s : ℝ} (hs : 0 < s) :
    Summable (fun n : ℤ => Real.exp (|(n : ℝ)| * (-s / 3))) := by
  have hg := summable_geometric_of_lt_one (Real.exp_pos (-s / 3)).le
    (Real.exp_lt_one_iff.mpr (show -s / 3 < 0 by linarith))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa only [Int.cast_neg,abs_neg,Int.cast_natCast,
    Nat.abs_cast,Real.exp_nat_mul] using hg

private theorem axes {d : ℕ} {a : ℤ → ℝ} (ha : Summable a) :
    Summable (fun k : Fin d → ℤ => ∏ i, a (k i)) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d+1) => ℤ)
    have hs := summable_mul_of_summable_norm ha.norm ih.norm
    apply e.summable_iff.mp
    refine hs.congr fun k => ?_
    simp only [Function.comp_apply,Fin.prod_univ_succ (n:=d),e,
      Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]

theorem lattice {s : ℝ} (hs : 0 < s) :
    Summable (fun k : Momentum => Real.exp (-s * omega k)) := by
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_
    (axes (d:=3) (coordinate hs))
  intro k
  rw [← Real.exp_sum,Real.exp_le_exp]
  have h (i : Fin 3) : |(k i : ℝ)| ≤ omega k := by
    rw [← Real.sqrt_sq_eq_abs,Scalar.omega]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum
      (f := fun j => (k j : ℝ)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  calc
    -s * omega k = ∑ _ : Fin 3, omega k * (-s / 3) := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      push_cast
      ring
    _ ≤ _ := sum_le_sum fun i _ =>
      mul_le_mul_of_nonpos_right (h i) (by linarith)

/-- The two zero labels may harmlessly be counted once each in this one-particle sum. -/
def weight (s : ℝ) (k : Momentum) := Real.exp (-s * omega (code.symm k).1)

theorem modes {s : ℝ} (hs : 0 < s) : Summable (weight s) := by
  have h₂ : Summable (fun _ : Fin 2 => (1 : ℝ)) := (hasSum_fintype _).summable
  have h := summable_mul_of_summable_norm (lattice hs).norm h₂.norm
  apply code.summable_iff.mp
  refine h.congr fun k => ?_
  simp only [Function.comp_apply,weight,code.symm_apply_apply,mul_one]

theorem weight_le {s : ℝ} (hs : 0 < s) {k : Momentum} (hk : (code.symm k).1 ≠ 0) :
    weight s k ≤ Real.exp (-s) := by
  have hz : ¬ HasZero (k ::ₘ (0 : Occ)) := by
    rintro ⟨j,hj,h0⟩
    simp only [Multiset.mem_cons,Multiset.notMem_zero,or_false] at hj
    exact hk (hj ▸ h0)
  have h := total_ge hz (by simp)
  rw [total_cons,show total 0 = 0 by simp [total],add_zero] at h
  exact Real.exp_le_exp.mpr (by nlinarith)

#print axioms modes
#print axioms weight_le
end ADM.Slice.Tidal.Fock.Thermal
