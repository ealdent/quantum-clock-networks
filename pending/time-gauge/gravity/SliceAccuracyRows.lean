import SliceAccuracyContinuation

/-! # Endpoint derivative of the finite tilt coefficients -/
noncomputable section
namespace ADM.Slice
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000


namespace Accuracy
open Pair Cone
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {P : ι → Op E} {i j : ι} {S T : Finset ι} {r a b : ι → ℝ}
  {z : Jet} {F : ι → Frame} {i₀ : ι} {h : ℝ}

variable {M : ℝ}
omit [Fintype ι] in
theorem analytic_mask {u : ℝ → ι → ℝ} {s : ℝ} (i : ι)
    (hu : ∀ i ∈ S, AnalyticAt ℝ (fun t => u t i) s) :
    AnalyticAt ℝ (fun t => masked S (u t) i) s := by
  by_cases hi : i ∈ S
  · simp only [masked_mem _ hi]
    exact hu i hi
  · simp only [masked_notMem _ hi]
    exact analyticAt_const

omit [Fintype ι] in
theorem deriv_mask {u : ℝ → ι → ℝ} {d : ι → ℝ} (i : ι)
    (hu : ∀ i ∈ S, HasDerivAt (fun t => u t i) (d i) 0) :
    HasDerivAt (fun t => masked S (u t) i) (masked S d i) 0 := by
  by_cases hi : i ∈ S
  · simp only [masked_mem _ hi]
    exact hu i hi
  · simp only [masked_notMem _ hi]
    exact hasDerivAt_const _ _

def regularRow (S : Finset ι) (r a b : ι → ℝ) (M t : ℝ) :=
  coeff S (speedU r a b M t) (speedV r a b M t) (speedW r a b M t)

def spreadRow (S : Finset ι) (p : ι → ℝ) :=
  coeff S p p (fun i => p i ^ 2)

theorem analytic_row (r : ι → ℝ) (ha : ∀ i ∈ S, a i ≤ M) (hb : ∀ i ∈ S, b i < a i) :
    AnalyticOnNhd ℝ (regularRow S r a b M) (Icc 0 1) := by
  intro t ht
  apply AnalyticAt.pi (f := fun ij s => regularRow S r a b M s ij)
  rintro ⟨i,j⟩
  have hu := analytic_mask (u:=speedU r a b M) (S:=S) i
    (fun k hk => analyticU r (ha k hk) (hb k hk) ht)
  have hv := analytic_mask (u:=speedV r a b M) (S:=S) j
    (fun k hk => analyticV r (ha k hk) (hb k hk) ht)
  have hw := analytic_mask (u:=speedW r a b M) (S:=S) j
    (fun k hk => analyticW r (ha k hk) (hb k hk) ht)
  exact (hu.mul hv).sub hw

theorem deriv_row (r : ι → ℝ) (ha : ∀ i ∈ S, a i ≤ M) (hb : ∀ i ∈ S, b i < a i) :
    HasDerivAt (regularRow S r a b M) (spreadRow S (reading r a b M)) 0 := by
  apply hasDerivAt_pi.mpr
  rintro ⟨i,j⟩
  let p := reading r a b M
  have hu := deriv_mask (u:=speedU r a b M) (d:=p) (S:=S) i
    (fun k hk => derivU r (ha k hk) (hb k hk))
  have hv := deriv_mask (u:=speedV r a b M) (d:=fun _ => 0) (S:=S) j
    (fun k hk => derivV r (ha k hk) (hb k hk))
  have hw := deriv_mask (u:=speedW r a b M) (d:=fun k => p k ^ 2) (S:=S) j
    (fun k hk => derivW r (ha k hk) (hb k hk))
  have hj : masked S (speedV r a b M 0) j = masked S p j := by
    by_cases he : j ∈ S
    · rw [masked_mem _ he,masked_mem _ he,valueV r (ha j he) (hb j he)]
    · rw [masked_notMem _ he,masked_notMem _ he]
  have hz : masked S (fun _ => 0) j = 0 := by simp [masked]
  have hd := (hu.fun_mul hv).sub hw
  rw [hj,hz,mul_zero,add_zero] at hd
  exact hd
#print axioms analytic_mask
#print axioms deriv_mask
#print axioms analytic_row
#print axioms deriv_row

end Accuracy

end ADM.Slice
