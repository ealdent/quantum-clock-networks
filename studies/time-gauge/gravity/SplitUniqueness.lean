import SplitKernel

/-! # Uniqueness among all regular integral kernels modulo contact terms

Finite rank is unnecessary here. A map with a smooth integral kernel
that is killed by finitely many commutators with a single separating
multiplier must vanish. Thus no other smooth kernel can give the full
Hessian up to a differential operator of arbitrary finite order.
-/
noncomputable section
namespace Wheeler.Region
open TorusSpace Contact
variable {J : Type} [Fintype J]
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 650000

omit [Fintype J] in
private theorem eig_zero (p : Fields J) (c : ℝ) (h : fieldMult J (sn 0) p = c • p) :
    p = 0 := by
  let S := Submodule.span ℝ ({p} : Set (Fields J))
  have fin : Module.Finite ℝ S := by unfold S; infer_instance
  have st : ∀ v ∈ S, fieldMult J (sn 0) v ∈ S := by
    intro v hv
    obtain ⟨t,rfl⟩ := Submodule.mem_span_singleton.mp hv
    rw [map_smul, h, smul_smul]
    exact Submodule.mem_span_singleton.mpr ⟨_,rfl⟩
  have eq := noModes_fields J S fin st
  exact (Submodule.eq_bot_iff _).mp eq p (Submodule.subset_span rfl)

private theorem pairing_multiplier (s : R) (p v : Fields J) :
    pairing p (fieldMult J s v) = pairing (fieldMult J s p) v := by
  simp only [pairing_def, fieldMult_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg avg (by ring)

private theorem local_row_zero {T : Module.End ℝ (Fields J)}
    (hl : Local (fieldMult J (sn 0)) (fieldMult J (sn 0)) T)
    (x : Point) (i : J) (p : Fields J)
    (h : ∀ v, pairing p v = eval x (T v i)) : p = 0 := by
  obtain ⟨n, hn⟩ := hl
  induction n generalizing T p with
  | zero =>
    change T = 0 at hn
    apply pairing_separates
    intro v
    rw [h, hn, LinearMap.zero_apply, Pi.zero_apply, map_zero]
  | succ n ih =>
    apply eig_zero p (eval x (sn 0))
    apply sub_eq_zero.mp
    apply ih (T := delta (fieldMult J (sn 0)) (fieldMult J (sn 0)) T)
    · intro v
      rw [map_sub, LinearMap.sub_apply, ← pairing_multiplier, map_smul,
      LinearMap.smul_apply, smul_eq_mul, h, h]
      simp only [delta_apply, LinearMap.sub_apply, LinearMap.comp_apply, Pi.sub_apply,
        map_sub, fieldMult_apply, map_mul]
    · exact hn

theorem regular_local_zero {T : Module.End ℝ (Fields J)} {K : Point → J → Fields J}
    (h : Represents T K) (hl : Local (fieldMult J (sn 0)) (fieldMult J (sn 0)) T) :
    K = 0 ∧ T = 0 := by
  have e : K = 0 := funext fun x => funext fun i => local_row_zero hl x i _ (h x i)
  refine ⟨e, LinearMap.ext fun v => funext fun i => eval_ext fun x => ?_⟩
  rw [← h x i v, e]
  simp

variable [DecidableEq J] (B : Region J) (z : B.Config)

/-- The full second variation determines every regular row uniquely
once the residual is required to have finite differential order.
Only a single multiplier is needed in the locality hypothesis. -/
theorem kernel_unique (F : Poly B.Form)
    {T : Module.End ℝ (Fields J)} {K : Point → J → Fields J} (h : Represents T K)
    (hl : Local (fieldMult J (sn 0)) (fieldMult J (sn 0)) (B.calculus.secondMap z F - T)) :
    K = B.mixedRow z F ∧ T = B.calculus.mixed z F := by
  have hr : Represents (T - B.calculus.mixed z F) (K - B.mixedRow z F) := by
    intro x i v
    simp only [Pi.sub_apply, map_sub, LinearMap.sub_apply, h x i v, row_action]
  have ht : Local (fieldMult J (sn 0)) (fieldMult J (sn 0)) (T - B.calculus.mixed z F) := by
    rw [show T - B.calculus.mixed z F =
        B.calculus.diagonal z F - (B.calculus.secondMap z F - T) by
          unfold Calculus.secondMap
          abel]
    exact (B.locality.local_diagonal z F).sub hl
  have e := regular_local_zero hr ht
  exact ⟨sub_eq_zero.mp e.1,sub_eq_zero.mp e.2⟩

#print axioms regular_local_zero
#print axioms kernel_unique
end Wheeler.Region
