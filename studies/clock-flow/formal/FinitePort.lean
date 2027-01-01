import ClockFlow.SparseCount

/-! From an abstract finite forecast to actual detector probabilities.
Additional rows can express any other signal at known distance. -/
noncomputable section
namespace ClockFlow.Prediction.Family
open Mirror Module Submodule Filter Topology
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {q : ℝ} (H : Family E ι q)

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (P : Port H.toMirror Y)

def valid : Prop := ∀ m n, m+1 = 2*n → ∀ z ∈ H.extra m, P.reduce n (H.reflect n z) = 0

omit [CompleteSpace E] in
theorem reads (i : ι) (n j : ℕ) (h : j ≤ 2*n) :
    P.reduce n (H.reflect n (H.v i j)) = -weight q n j • P.B n (P.g i) := by
  by_cases a : j ≤ n
  · exact P.read _ _ _ a
  have u : H.reflect n (H.v i j) = H.reflect n (H.v i (2*n-j)) := by
    rw [reflect_def,reflect_def,← H.flip _ _ _ h,H.twice,add_comm]
  rw [u,P.read _ _ _ (by omega),weight,weight,Nat.sub_sub_self h,add_comm]

omit [CompleteSpace E] in
theorem invisible (n : ℕ) (i : ι) (j : ℕ) (h : j+2 ≤ 2*n) :
    P.reduce n (H.reflect n (H.row i j)) = 0 := by
  rw [row,map_sub,map_smul,map_smul,map_add,map_sub,map_smul,map_smul,map_add,
    H.reads P i _ _ (by omega),H.reads P i _ _ (by omega),H.reads P i _ _ h,
    smul_smul,← add_smul,smul_smul,← sub_smul,weight,weight,weight]
  suffices (1+q^2)*(-(q^(j+1)+q^(2*n-(j+1)))) -
      q*(-(q^j+q^(2*n-j)) + -(q^(j+2)+q^(2*n-(j+2)))) = 0 by rw [this,zero_smul]
  rw [show 2*n-j = 2*n-(j+2)+2 by omega,show 2*n-(j+1) = 2*n-(j+2)+1 by omega]
  simp only [pow_succ]
  ring

theorem access (l : H.valid P) (i : ι) {m n : ℕ} (d : m+1 = 2*n) :
    P.reduce n (H.reflect n (H.fit m i)) = -(1+q^(2*n)) • P.B n (P.g i) := by
  let A := (P.reduce n).comp ((H.reflect n).mkContinuous 2 (H.bound n))
  have s : H.v i 0-H.fit m i ∈ (H.rows m).topologicalClosure := by
    rw [← orthogonal_orthogonal_eq_closure]
    exact sub_starProjection_mem_orthogonal _
  have v : H.rows m ≤ LinearMap.ker A := by
    rw [rows,span_le]
    rintro z (⟨j,k,h,rfl⟩|h)
    · exact H.invisible P _ _ _ (by omega)
    exact l m n d z h
  have b := topologicalClosure_minimal _ v (ContinuousLinearMap.isClosed_ker A) s
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero] at b
  change P.reduce n (H.reflect n (H.v i 0)) = P.reduce n (H.reflect n (H.fit m i)) at b
  rw [← b,P.read _ _ _ (Nat.zero_le _),weight,pow_zero,Nat.sub_zero]

theorem measured (l : H.valid P) (i : ι) {n : ℕ} (a : 0 < n) :
    (1+q^(2*n))*P.rescaled i n/2 ≤ H.score n i := by
  let z := H.reflect n (H.fit (2*n-1) i)
  have h : q^n • P.B n (P.L n z) = -(1+q^(2*n)) • P.B n (P.g i) :=
    H.access P l i (show 2*n-1+1 = 2*n by omega)
  have k := congrArg (fun y : Y => ‖y‖^2) h
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,neg_sq] at k
  have p := H.pos
  have w := ((P.bounded n).bound (P.L n z)).trans
    (pow_le_pow_left₀ (norm_nonneg _) (P.contract _ _) 2)
  change ‖P.B n (P.L n z)‖^2 ≤ ‖z‖^2 at w
  change (1+q^(2*n))*(‖P.B n (P.g i)‖^2/(q^n)^2)/2 ≤ ‖z‖^2/(2*(1+q^(2*n)))
  field_simp
  linarith only [k,mul_le_mul_of_nonneg_left w (sq_nonneg (q^n))]

end ClockFlow.Prediction.Family
