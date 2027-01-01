import TorusGravitonBase

/-! # Positive binomial effects in the physical gravitational Hilbert space -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000
open AntiWick.Infinite (neutral End)
namespace Sample
abbrev Hilbert := ↥AntiWick.Infinite.neutral
variable {K : AntiWick.Infinite.End} {x : Hilbert} {n : ℕ} {T t ε y : ℝ}

def ev (x : Hilbert) : End →ₗ[ℝ] ℝ :=
  (Complex.reCLM.comp (((innerSL ℂ x).restrictScalars ℝ).comp
    ((ContinuousLinearMap.apply ℂ Hilbert x).restrictScalars ℝ))).toLinearMap

theorem ev_eq (x : Hilbert) (K : End) : ev x K = (⟪x,K x⟫_ℂ).re := rfl

@[simp] theorem ev_one (x : Hilbert) : ev x 1 = ‖x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜:=ℂ) x

theorem ev_square (hK : IsSelfAdjoint K) (x : Hilbert) :
    ev x (K ^ 2) = ‖K x‖ ^ 2 := by
  have h : ⟪K x,K x⟫_ℂ = ⟪x,K (K x)⟫_ℂ := hK.isSymmetric _ _
  rw [ev_eq,sq,ContinuousLinearMap.mul_apply,← h]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

theorem ev_le (hc : ‖K‖ ≤ 1) (x : Hilbert) : |ev x K| ≤ ‖x‖ ^ 2 := by
  have h := K.le_of_opNorm_le hc x
  rw [one_mul] at h
  rw [ev_eq,sq]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _)))

def Positive (M : End) : Prop := ∀ x : Hilbert, 0 ≤ ev x M

private theorem sandwich {M : End} (hK : IsSelfAdjoint K) (hM : Positive M) :
    Positive (K * M * K) := by
  intro x
  have h : ⟪K x,M (K x)⟫_ℂ = ⟪x,K (M (K x))⟫_ℂ := hK.isSymmetric _ _
  rw [ev_eq,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,← h]
  exact hM (K x)

private theorem powers {M : End} (hK : IsSelfAdjoint K) (hc : Commute K M)
    (h0 : Positive M) (h1 : Positive (K*M)) (n : ℕ) : Positive (K ^ n * M) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [pow_zero,one_mul] using h0
  | one => simpa only [pow_one] using h1
  | more n h _ =>
    have ht := sandwich hK h
    rw [← mul_assoc K (K^n) M,mul_assoc _ M K,← hc.eq,← mul_assoc,← pow_succ' K n,
      ← pow_succ] at ht
    exact ht

theorem ev_real (x : Hilbert) (r : ℝ) (M : End) : ev x ((r:ℂ) • M) = r * ev x M := by
  rw [ev_eq,ContinuousLinearMap.smul_apply,inner_smul_right,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,ev_eq]

def yes (K : End) : End := ((1/2:ℝ):ℂ) • (1 + K)
def no (K : End) : End := ((1/2:ℝ):ℂ) • (1 - K)

theorem yes_no (K : End) : yes K + no K = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [yes,no,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.one_apply,ContinuousLinearMap.smul_apply]
  rw [← smul_add,show x+K x+(x-K x)=x+x by abel,smul_add,← add_smul]
  norm_num

theorem commutes (K : End) : Commute (yes K) (no K) := by
  have h : no K = 1 - yes K := by rw [← yes_no K,add_sub_cancel_left]
  rw [h]
  exact (Commute.one_right _).sub_right (Commute.refl _)

theorem mix (r : ℂ) (A B : End) :
    (r • A)*(r • B) = r • (r • (A*B)) := by
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.mul_apply,map_smul]

private theorem half_sa {M : End} (h : IsSelfAdjoint M) :
    IsSelfAdjoint (((1/2:ℝ):ℂ) • M) := by
  unfold IsSelfAdjoint
  rw [star_smul,show star M = M from h,Complex.star_def,Complex.conj_ofReal]

private theorem plus_sa {R : Type} [Ring R] [StarRing R] {A : R}
    (h : IsSelfAdjoint A) : IsSelfAdjoint (1+A) := by
  unfold IsSelfAdjoint
  rw [star_add,star_one,show star A = A from h]

private theorem minus_sa {R : Type} [Ring R] [StarRing R] {A : R}
    (h : IsSelfAdjoint A) : IsSelfAdjoint (1-A) := by
  unfold IsSelfAdjoint
  rw [star_sub,star_one,show star A = A from h]

theorem yes_sa (ha : IsSelfAdjoint K) : IsSelfAdjoint (yes K) := by
  exact half_sa (plus_sa (R:=End) ha)

theorem no_sa (ha : IsSelfAdjoint K) : IsSelfAdjoint (no K) := by
  exact half_sa (minus_sa (R:=End) ha)

theorem yes_pos (hc : ‖K‖ ≤ 1) : Positive (yes K) := by
  intro x
  rw [yes,ev_real,map_add,ev_one]
  linarith [(abs_le.mp (ev_le hc x)).1]

theorem no_pos (hc : ‖K‖ ≤ 1) : Positive (no K) := by
  intro x
  rw [no,ev_real,map_sub,ev_one]
  linarith [(abs_le.mp (ev_le hc x)).2]

theorem both_pos (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) : Positive (yes K * no K) := by
  intro x
  have e : (1+K)*(1-K) = 1-K^2 := by
    rw [add_mul,mul_sub,mul_sub,sq,mul_one,mul_one,one_mul]; abel
  rw [yes,no,mix,e,ev_real,ev_real,map_sub,ev_one,ev_square ha]
  have hb := K.le_of_opNorm_le hc x
  rw [one_mul] at hb
  linarith [pow_le_pow_left₀ (norm_nonneg _) hb 2]

theorem power_pos (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (k m : ℕ) :
    Positive (yes K ^ k * no K ^ m) := by
  have h₀ : Positive (no K ^ m) := by
    have h := powers (no_sa ha) (Commute.one_right _) (fun x => by rw [ev_one]; positivity)
      (by simpa only [mul_one] using no_pos hc) m
    rwa [mul_one] at h
  have h₁ : Positive (yes K * no K ^ m) := by
    rw [((commutes K).pow_right m).eq]
    exact powers (no_sa ha) (commutes K).symm (yes_pos hc)
      (by rw [← (commutes K).eq]; exact both_pos ha hc) m
  exact powers (yes_sa ha) ((commutes K).pow_right m) h₀ h₁ k

/-- One effect on a single copy, indexed by a success count k. -/
def effect (K : End) (n k : ℕ) : End := n.choose k • (yes K ^ k * no K ^ (n-k))

theorem effect_pos (ha : IsSelfAdjoint K) (hc : ‖K‖ ≤ 1) (n k : ℕ) :
    Positive (effect K n k) := by
  intro x
  rw [effect,map_nsmul]
  exact nsmul_nonneg (power_pos ha hc _ _ x) _

private theorem factors_sa {R : Type} [Ring R] [StarRing R] {A B : R}
    (h : IsSelfAdjoint A) (g : IsSelfAdjoint B) (c : Commute A B) (n k : ℕ) :
    IsSelfAdjoint (n.choose k • (A^k * B^(n-k))) := by
  unfold IsSelfAdjoint
  rw [star_nsmul,star_mul,star_pow,star_pow,
    show star B = B from g,show star A = A from h,← (c.pow_pow k (n-k)).eq]

theorem effect_sa (ha : IsSelfAdjoint K) (n k : ℕ) :
    IsSelfAdjoint (effect K n k) :=
  factors_sa (R:=End) (yes_sa ha) (no_sa ha) (commutes K) n k

theorem total_range (K : End) (n : ℕ) :
    ∑ k ∈ Finset.range (n+1), effect K n k = 1 := by
  simp only [effect,nsmul_eq_mul']
  rw [← (commutes K).add_pow n,yes_no,one_pow]

theorem total (K : End) (n : ℕ) : ∑ k : Fin (n+1), effect K n k.val = 1 := by
  rw [Fin.sum_univ_eq_sum_range (effect K n),total_range]

#print axioms power_pos
#print axioms effect_pos
#print axioms effect_sa
#print axioms total

end Sample
end ADM.Quantum.Osgood.Pair
