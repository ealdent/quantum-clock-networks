import TorusGravitonSampleFixed

/-! # Positive products of commuting binomial effects

For a positive form A commuting with a self-adjoint contraction K,
the bounded sequence ⟨Kⁿx, A Kⁿx⟩ is convex and hence decreasing.
This gives positivity after multiplication by either (1 ± K)/2.
No choice of a joint eigenbasis or additional functional calculus is needed.
-/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.Joint
open AntiWick.Infinite (End)
open Sample (Hilbert ev ev_eq ev_real Positive)
open scoped InnerProductSpace ComplexConjugate
variable {K L A : End} {m : ℕ} {x : Hilbert} {y z C ε : ℝ}
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

private theorem comm_apply (hc : Commute A K) (x : Hilbert) :
    A (K x) = K (A x) :=
  congrArg (fun T : End => T x) hc.eq

private theorem ev_sub (hK : IsSelfAdjoint K) (hc : Commute A K) (x : Hilbert) :
    ev (x - K x) A = ev x A - 2 * ev x (A*K) + ev (K x) A := by
  have h : ⟪K x, A x⟫_ℂ = ⟪x, K (A x)⟫_ℂ := hK.isSymmetric _ _
  simp only [ev_eq,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re,
    ContinuousLinearMap.mul_apply,h,← comm_apply hc x]
  ring

private theorem ev_add (hK : IsSelfAdjoint K) (hc : Commute A K) (x : Hilbert) :
    ev (x + K x) A = ev x A + 2 * ev x (A*K) + ev (K x) A := by
  have h : ⟪K x, A x⟫_ℂ = ⟪x, K (A x)⟫_ℂ := hK.isSymmetric _ _
  simp only [ev_eq,map_add,inner_add_left,inner_add_right,Complex.add_re,
    ContinuousLinearMap.mul_apply,h,← comm_apply hc x]
  ring

private theorem square_sa {R : Type} [Ring R] [StarRing R] {a : R} (h : IsSelfAdjoint a) :
    IsSelfAdjoint (a ^ 2) := h.pow 2

private theorem convex_step (hA : Positive A) (hK : IsSelfAdjoint K)
    (hc : Commute A K) (x : Hilbert) :
    ev (K x) A - ev x A ≤ ev (K (K x)) A - ev (K x) A := by
  have h : ⟪K x, A (K x)⟫_ℂ = ⟪x, K (A (K x))⟫_ℂ := hK.isSymmetric _ _
  have h₂ : ev x (A * K ^ 2) = ev (K x) A := by
    rw [ev_eq,ev_eq,sq,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
      comm_apply hc (K x),← h]
  have e := hA (x - (K ^ 2) x)
  have hsq : IsSelfAdjoint (K ^ 2) := square_sa (R:=End) hK
  rw [ev_sub hsq (hc.pow_right 2),h₂,sq,ContinuousLinearMap.mul_apply] at e
  linarith only [e]

private theorem ev_bound (A : End) {u v : Hilbert} (h : ‖u‖ ≤ ‖v‖) :
    ev u A ≤ ‖A‖ * ‖v‖ ^ 2 := by
  rw [ev_eq]
  exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans (calc
      ‖u‖ * ‖A u‖ ≤ ‖v‖ * (‖A‖ * ‖v‖) :=
        mul_le_mul h ((A.le_opNorm u).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _)))
          (norm_nonneg _) (norm_nonneg _)
      _ = ‖A‖ * ‖v‖ ^ 2 := by ring)))

/-- The contraction inequality survives weighting by a commuting positive form. -/
theorem weighted_contraction (hA : Positive A) (hK : IsSelfAdjoint K)
    (nK : ‖K‖ ≤ 1) (hc : Commute A K) (x : Hilbert) :
    ev (K x) A ≤ ev x A := by
  by_contra! h
  let δ := ev (K x) A - ev x A
  have hd : 0 < δ := sub_pos.mpr h
  have grow (n : ℕ) : ∃ u : Hilbert, ‖u‖ ≤ ‖x‖ ∧
      ev x A + (n:ℝ) * δ ≤ ev u A ∧ δ ≤ ev (K u) A - ev u A := by
    induction n with
    | zero => exact ⟨x, le_rfl, by simp, le_rfl⟩
    | succ n ih =>
      obtain ⟨u,hu,hq,he⟩ := ih
      have hc' := K.le_of_opNorm_le nK u
      rw [one_mul] at hc'
      refine ⟨K u, hc'.trans hu, ?_, he.trans (convex_step hA hK hc u)⟩
      push_cast
      linarith only [hq,he]
  obtain ⟨n,hn⟩ := exists_nat_gt ((‖A‖ * ‖x‖ ^ 2 - ev x A) / δ)
  obtain ⟨u,hu,hq,_⟩ := grow n
  linarith only [(div_lt_iff₀ hd).mp hn,ev_bound A hu,hq]

theorem mul_csmul (A B : End) (r : ℂ) : A * (r • B) = r • (A*B) := by
  apply ContinuousLinearMap.ext
  intro u
  simp only [ContinuousLinearMap.mul_apply,ContinuousLinearMap.smul_apply,map_smul]

theorem csmul_mul (A B : End) (r : ℂ) : (r • A) * B = r • (A*B) := by
  apply ContinuousLinearMap.ext
  intro u
  rfl

private theorem comm_csmul (hc : Commute A K) (r : ℂ) : Commute A (r • K) := by
  show A * (r • K) = (r • K) * A
  rw [mul_csmul,csmul_mul,hc.eq]

theorem positive_yes (hA : Positive A) (hK : IsSelfAdjoint K)
    (nK : ‖K‖ ≤ 1) (hc : Commute A K) : Positive (A * Sample.yes K) := by
  intro x
  rw [Sample.yes,mul_csmul,ev_real,mul_add,mul_one,map_add]
  linarith only [hA (x + K x),ev_add hK hc x,weighted_contraction hA hK nK hc x]

theorem positive_no (hA : Positive A) (hK : IsSelfAdjoint K)
    (nK : ‖K‖ ≤ 1) (hc : Commute A K) : Positive (A * Sample.no K) := by
  intro x
  rw [Sample.no,mul_csmul,ev_real,mul_sub,mul_one,map_sub]
  linarith only [hA (x - K x),ev_sub hK hc x,weighted_contraction hA hK nK hc x]

theorem yes_comm (hc : Commute A K) : Commute A (Sample.yes K) :=
  comm_csmul ((Commute.one_right A).add_right hc) _

theorem no_comm (hc : Commute A K) : Commute A (Sample.no K) :=
  comm_csmul ((Commute.one_right A).sub_right hc) _

theorem effect_comm (hc : Commute A K) (m k : ℕ) : Commute A (Sample.effect K m k) :=
  (((yes_comm hc).pow_right k).mul_right ((no_comm hc).pow_right (m-k))).smul_right _

private theorem positive_powers {B : End}
    (hp : ∀ {M : End}, Positive M → Commute M K → Positive (M * B))
    (hb : Commute B K) (ha : Positive A) (hc : Commute A K) (n : ℕ) :
    Positive (A * B ^ n) := by
  induction n with
  | zero => rwa [pow_zero,mul_one]
  | succ n ih =>
    rw [pow_succ,← mul_assoc]
    exact hp ih (hc.mul_left (hb.pow_left n))

/-- Every binomial effect preserves positivity under a commuting left factor. -/
theorem positive_effect (hA : Positive A) (hK : IsSelfAdjoint K)
    (nK : ‖K‖ ≤ 1) (hc : Commute A K) (m k : ℕ) :
    Positive (A * Sample.effect K m k) := by
  have hy := (yes_comm (Commute.refl K)).symm
  have hn := (no_comm (Commute.refl K)).symm
  have hp := positive_powers (fun h g => positive_yes h hK nK g) hy hA hc k
  have hq := positive_powers (fun h g => positive_no h hK nK g) hn hp
    (hc.mul_left (hy.pow_left k)) (m-k)
  intro x
  rw [Sample.effect,mul_smul_comm,← mul_assoc,map_nsmul]
  exact nsmul_nonneg (hq x) _

#print axioms weighted_contraction
#print axioms positive_effect

end ADM.Quantum.Osgood.Pair.Joint
