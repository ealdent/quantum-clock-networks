import TorusCanonicalEffectsRows

/-! # A commuting positive weight preserves matrix positivity

We use convexity along iterates of a self-adjoint contraction.
No functional calculus for the weight is required. -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Apparatus
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Classical
open LatticeCharge (Site)
open AntiWick.Infinite (AllOcc neutral End momentum)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open ADM.Slice.Tidal
open ADM.Slice.Tidal.Fock (WaveMode)
open ADM.Slice.Tidal.Fock.Lift (Reserve)
open Fock.Convention (convert)
open Pair.Sample (Positive ev IsPOVM)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000
variable {ι : Type*} [Fintype ι] {A : ι → ι → End} {K : End}

private def form (A : ι → ι → End) (x : ι → ↥neutral) : ℝ :=
  ∑ i, ∑ j, (⟪x i,A i j (x j)⟫_ℂ).re

private def cap (A : ι → ι → End) (x : ι → ↥neutral) : ℝ :=
  ∑ i, ∑ j, ‖x i‖ * (‖A i j‖ * ‖x j‖)

private theorem bound (A : ι → ι → End) (x : ι → ↥neutral) : form A x ≤ cap A x := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left ((A i j).le_opNorm _) (norm_nonneg _)))

private theorem cap_mono (A : ι → ι → End) (x : ι → ↥neutral) (hk : ‖K‖ ≤ 1) :
    cap A (fun i => K (x i)) ≤ cap A x := by
  have h (i : ι) : ‖K (x i)‖ ≤ ‖x i‖ := by
    simpa only [one_mul] using K.le_of_opNorm_le hk (x i)
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul (h i) (mul_le_mul_of_nonneg_left (h j) (norm_nonneg (A i j)))
      (mul_nonneg (norm_nonneg (A i j)) (norm_nonneg (K (x j)))) (norm_nonneg (x i))

private theorem expand (x : ι → ↥neutral) (hs : IsSelfAdjoint K)
    (hc : ∀ i j, Commute K (A i j)) :
    form A (fun i => x i - K (x i)) =
      form A x - form (fun i j => K * A i j) x -
        form (fun i j => K * A i j) x + form A (fun i => K (x i)) := by
  have hleft (i j : ι) : ⟪K (x i),A i j (x j)⟫_ℂ = ⟪x i,K (A i j (x j))⟫_ℂ :=
    hs.isSymmetric _ _
  have hright (i j : ι) : A i j (K (x j)) = K (A i j (x j)) :=
    DFunLike.congr_fun (hc i j).eq.symm _
  simp only [form,map_sub,inner_sub_left,inner_sub_right,Complex.sub_re,
    ContinuousLinearMap.mul_apply,hright,hleft,Finset.sum_sub_distrib]
  ring

private theorem convex (hp : BlockPos A) (hs : IsSelfAdjoint K)
    (hc : ∀ i j, Commute K (A i j)) (x : ι → ↥neutral) :
    form A (fun i => K (x i)) - form A x ≤
      form A (fun i => K (K (x i))) - form A (fun i => K (x i)) := by
  have hsq {R : Type} [Ring R] [StarRing R] {L : R} (h : IsSelfAdjoint L) :
      IsSelfAdjoint (L^2) := h.pow 2
  have he : form (fun i j => K^2 * A i j) x = form A (fun i => K (x i)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hleft (z : ↥neutral) : ⟪K (x i),z⟫_ℂ = ⟪x i,K z⟫_ℂ := hs.isSymmetric _ _
    rw [hleft,← ContinuousLinearMap.mul_apply (A i j) K,← (hc i j).eq,sq]
    rfl
  have h : 0 ≤ form A (fun i => x i - (K^2) (x i)) := hp _
  rw [expand x (hsq (R:=End) hs) (fun i j => (hc i j).pow_left 2),he,sq] at h
  simp only [ContinuousLinearMap.mul_apply] at h
  linarith only [h]

private theorem grow (hp : BlockPos A) (hs : IsSelfAdjoint K)
    (hc : ∀ i j, Commute K (A i j)) (hk : ‖K‖ ≤ 1) (x : ι → ↥neutral) (n : ℕ) :
    form A x + n * (form A (fun i => K (x i)) - form A x) ≤ cap A x := by
  induction n generalizing x with
  | zero => simpa using bound A x
  | succ n ih =>
    have h₁ := (ih (fun i => K (x i))).trans (cap_mono A x hk)
    have h₂ := mul_le_mul_of_nonneg_left (convex hp hs hc x) (Nat.cast_nonneg (α:=ℝ) n)
    rw [Nat.cast_succ]
    linarith only [h₁,h₂]

theorem block_weight (hp : BlockPos A) (hs : IsSelfAdjoint K)
    (hc : ∀ i j, Commute K (A i j)) (hk : ‖K‖ ≤ 1) :
    BlockPos (fun i j => (1-K) * A i j) := by
  intro x
  have hb : form A (fun i => K (x i)) ≤ form A x := by
    by_contra! h
    obtain ⟨m,hm⟩ := exists_nat_gt ((cap A x - form A x) /
      (form A (fun i => K (x i)) - form A x))
    linarith only [(div_lt_iff₀ (sub_pos.mpr h)).mp hm,grow hp hs hc hk x m]
  have h : 0 ≤ form A (fun i => x i - K (x i)) := hp _
  rw [expand x hs hc] at h
  change 0 ≤ form (fun i j => (1-K) * A i j) x
  have he : form (fun i j => (1-K) * A i j) x =
      form A x - form (fun i j => K * A i j) x := by
    simp only [form,sub_mul,one_mul,ContinuousLinearMap.sub_apply,inner_sub_right,
      Complex.sub_re,Finset.sum_sub_distrib]
  rw [he]
  linarith only [h,hb]

#print axioms block_weight
end ADM.Quantum.Osgood.Quadratic.Canonical.Apparatus
