import ClockFlow.Krylov

/-! Each orthonormal stage is reachable from the left and the right.
The restriction of the static law couples exact neighbors, and only
neighbors. These properties concern the reconstructed coefficient space. -/
noncomputable section
namespace ClockFlow.Distance
open Finset Module Submodule
variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup G] [Module ℝ G] {T : End ℝ E} {l r : E} {d : ℕ}

theorem left_support (T : End ℝ E) (l : E) (i : Fin (d+1)) (F : E →ₗ[ℝ] G)
    (h : ∀ n ≤ i.val, F ((T^n) l) = 0) : F (stage T l i) = 0 := by
  have a : span ℝ (power T l '' Set.Iic i) ≤ LinearMap.ker F := by
    apply span_le.mpr
    rintro _ ⟨j,k,rfl⟩
    exact h j.val k
  exact a (stage_in T l i)

theorem distant (T : End ℝ E) (l : E) {i j : Fin (d+1)} (h : i.val + 1 < j.val) :
    inner ℝ (stage T l j) (T (stage T l i)) = 0 := by
  apply left_support T l i ((innerₛₗ ℝ (stage T l j)).comp T)
  intro n hn
  let k : Fin (d+1) := ⟨n+1,by omega⟩
  have e : k < j := by change n+1 < j.val; omega
  have v := stage_left T l e
  change inner ℝ (stage T l j) ((T^(n+1)) l) = 0 at v
  rw [pow_succ',End.mul_apply] at v
  exact v

theorem Far.expand (h : Far d T l r) (dim : finrank ℝ E = d+1)
    (x : E) : ∑ i : Fin (d+1), inner ℝ (stage T l i) x • stage T l i = x := by
  have p := h.onb
  let U := OrthonormalBasis.mk p (le_of_eq
    (p.linearIndependent.span_eq_top_of_card_eq_finrank (by simp [dim])).symm)
  have e := U.sum_repr x
  simpa only [OrthonormalBasis.repr_apply_apply,U,OrthonormalBasis.coe_mk] using e

theorem Far.right_support (h : Far d T l r) (dim : finrank ℝ E = d+1)
    (i : Fin (d+1)) (F : E →ₗ[ℝ] G) (p : ∀ n ≤ d-i.val, F ((T^n) r) = 0) :
    F (stage T l i) = 0 := by
  have e : F (dual T r i) = 0 := p _ le_rfl
  rw [← h.expand dim (dual T r i),map_sum,sum_eq_single i] at e
  · rw [map_smul] at e
    exact (smul_eq_zero.mp e).resolve_left (h.reverse_diagonal i)
  · intro j _ ne
    rw [map_smul]
    rcases lt_or_gt_of_ne ne with s|s
    · rw [h.reverse_zero s,zero_smul]
    rw [h.right_support dim j F (fun n hn => p _ (by omega)),smul_zero]
  simp
termination_by d-i.val
decreasing_by omega

theorem Far.adjacent (h : Far d T l r) (dim : finrank ℝ E = d+1)
    {i j : Fin (d+1)} (e : i.val+1 = j.val) :
    inner ℝ (stage T l j) (T (stage T l i)) ≠ 0 := by
  intro z
  have k : T (dual T r j) = dual T r i := by
    unfold dual
    rw [show d-i.val = d-j.val+1 by omega,pow_succ',End.mul_apply]
  apply h.reverse_diagonal i
  rw [← k,← h.symm,← h.expand dim (T (stage T l i)),sum_inner]
  apply sum_eq_zero
  intro a _
  rw [real_inner_smul_left]
  rcases lt_trichotomy a j with m|rfl|m
  · rw [h.reverse_zero m,mul_zero]
  · rw [z,zero_mul]
  rw [distant T l (show i.val + 1 < a.val by omega),zero_mul]

end ClockFlow.Distance
