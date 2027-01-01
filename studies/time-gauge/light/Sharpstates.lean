import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension

/- **States in which a compact quantity is sharp.** A quantity `G` is given by a bounded operator that is its own adjoint. It is compact (`Packs`): the images of all states up to a given length lie, up to any error, near finitely many states. The states in which such a quantity has a sharp value span everything (`complete`), and those with values away from zero span a space of finite dimension (`few`). The version of Mathlib that is used here has this only for spaces of finite dimension. -/
namespace Sharpstates
open scoped InnerProductSpace
open Module.End Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {G : V →L[ℂ] V}

/-- The quantity `G` is compact: what it makes of all states up to the length `r` can be covered by finitely many balls of any given size. -/
def Packs (G : V →L[ℂ] V) : Prop := ∀ r : ℝ, TotallyBounded (G '' Metric.closedBall 0 r)

/-- A part of a bounded sequence is sent to a sequence that converges. -/
theorem Packs.part [CompleteSpace V] (h : Packs G) {r : ℝ} {x : ℕ → V} (hx : ∀ n, ‖x n‖ ≤ r) : ∃ (y : V) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (fun n => G (x (φ n))) atTop (𝓝 y) := by
  have K : IsCompact (closure (G '' Metric.closedBall 0 r)) := (h r).closure.isCompact_of_isClosed isClosed_closure
  obtain ⟨y, -, φ, hφ, hy⟩ := K.tendsto_subseq (x := fun n => G (x n)) fun n => subset_closure ⟨x n, mem_closedBall_zero_iff.mpr (hx n), rfl⟩
  exact ⟨y, φ, hφ, hy⟩

/-- How far `G (G x)` is from `m ^ 2` times `x`. -/
theorem gap (sym : ∀ x y, ⟪G x, y⟫_ℂ = ⟪x, G y⟫_ℂ) {m : ℝ} (hm : ‖G‖ = m) {x : V} (hx : ‖x‖ ≤ 1) : ‖G (G x) - ((m ^ 2 : ℝ) : ℂ) • x‖ ^ 2 ≤ m ^ 2 * (m ^ 2 - ‖G x‖ ^ 2) := by
  have e : RCLike.re ⟪G (G x), ((m ^ 2 : ℝ) : ℂ) • x⟫_ℂ = m ^ 2 * ‖G x‖ ^ 2 := by
    rw [inner_smul_right, sym, inner_self_eq_norm_sq_to_K]
    have h : ((m ^ 2 : ℝ) : ℂ) * ((‖G x‖ : ℝ) : ℂ) ^ 2 = ((m ^ 2 * ‖G x‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    exact (congrArg Complex.re h).trans (Complex.ofReal_re _)
  have a : ‖G (G x)‖ ^ 2 ≤ m ^ 2 * ‖G x‖ ^ 2 := by
    rw [← mul_pow, ← hm]
    exact pow_le_pow_left₀ (norm_nonneg _) (G.le_opNorm _) 2
  have b : ‖((m ^ 2 : ℝ) : ℂ) • x‖ ^ 2 ≤ m ^ 2 * m ^ 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), mul_pow, sq (m ^ 2)]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hx)
  rw [@norm_sub_sq ℂ, e]
  linarith

/-- A compact quantity has a sharp value in some state. -/
theorem one [CompleteSpace V] [Nontrivial V] (sym : ∀ x y, ⟪G x, y⟫_ℂ = ⟪x, G y⟫_ℂ) (cpt : Packs G) : ∃ μ : ℂ, ∃ v : V, v ≠ 0 ∧ G v = μ • v := by
  by_cases g0 : G = 0
  · obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨0, v, hv, by rw [g0, zero_smul]; rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, ‖G‖ = m := ⟨_, rfl⟩
  have m0 : 0 < m := by rw [← hm]; exact norm_pos_iff.mpr g0
  have m2 : ((m ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos m0 2).ne'
  have ex : ∀ n : ℕ, ∃ x : V, ‖x‖ < 1 ∧ m - 1 / ((n : ℝ) + 1) < ‖G x‖ := fun n => G.exists_lt_apply_of_lt_opNorm (by rw [hm]; exact sub_lt_self _ Nat.one_div_pos_of_nat)
  choose x x1 hx using ex
  have lim : Tendsto (fun n => ‖G (x n)‖) atTop (𝓝 m) := by
    have l : Tendsto (fun n : ℕ => m - 1 / ((n : ℝ) + 1)) atTop (𝓝 m) := by simpa using (tendsto_const_nhds (x := m)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds (fun n => (hx n).le) fun n => ?_
    exact (G.le_opNorm _).trans (by rw [hm]; exact mul_le_of_le_one_right m0.le (x1 n).le)
  have near : Tendsto (fun n => G (G (x n)) - ((m ^ 2 : ℝ) : ℂ) • x n) atTop (𝓝 0) := by
    have l : Tendsto (fun n => m ^ 2 * (m ^ 2 - ‖G (x n)‖ ^ 2)) atTop (𝓝 0) := by
      have e : m ^ 2 * (m ^ 2 - m ^ 2) = 0 := by ring
      rw [← e]
      exact (tendsto_const_nhds.sub (lim.pow 2)).const_mul (m ^ 2)
    have l' := (squeeze_zero (fun n => sq_nonneg _) (fun n => gap sym hm (x1 n).le) l).sqrt
    rw [Real.sqrt_zero] at l'
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (l'.congr fun n => Real.sqrt_sq (norm_nonneg _))
  obtain ⟨y, φ, hφ, hy⟩ := cpt.part (x := fun n => G (x n)) (r := m) fun n => (G.le_opNorm _).trans (by rw [hm]; exact mul_le_of_le_one_right m0.le (x1 n).le)
  have z : Tendsto (fun n => x (φ n)) atTop (𝓝 (((m ^ 2 : ℝ) : ℂ)⁻¹ • y)) := by
    have := (hy.sub (near.comp hφ.tendsto_atTop)).const_smul (((m ^ 2 : ℝ) : ℂ)⁻¹)
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    simp only [Function.comp, sub_sub_cancel, inv_smul_smul₀ m2]
  obtain ⟨w, hw⟩ : ∃ w, w = ((m ^ 2 : ℝ) : ℂ)⁻¹ • y := ⟨_, rfl⟩
  rw [← hw] at z
  have w1 : ‖G w‖ = m := tendsto_nhds_unique ((G.continuous.tendsto _).comp z).norm (lim.comp hφ.tendsto_atTop)
  have w0 : w ≠ 0 := fun h => by rw [h, map_zero, norm_zero] at w1; exact m0.ne w1
  have w2 : G (G w) = ((m ^ 2 : ℝ) : ℂ) • w := by
    have : ((m ^ 2 : ℝ) : ℂ) • w = y := by rw [hw, smul_inv_smul₀ m2]
    rw [this]
    exact tendsto_nhds_unique (((G.continuous.comp G.continuous).tendsto _).comp z) hy
  by_cases u : G w + (m : ℂ) • w = 0
  · exact ⟨-m, w, w0, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left u⟩
  · refine ⟨m, _, u, ?_⟩
    rw [map_add, map_smul, w2, smul_add, smul_smul, add_comm, Complex.ofReal_pow, sq]

/-- **The states in which a compact quantity is sharp span everything.** -/
theorem complete [CompleteSpace V] (sym : ∀ x y, ⟪G x, y⟫_ℂ = ⟪x, G y⟫_ℂ) (cpt : Packs G) : (⨆ μ, eigenspace (G : V →ₗ[ℂ] V) μ)ᗮ = ⊥ := by
  have s : (G : V →ₗ[ℂ] V).IsSymmetric := sym
  by_contra h
  have := (Submodule.nontrivial_iff_ne_bot).mpr h
  have inv := s.orthogonalComplement_iSup_eigenspaces_invariant
  set p := (⨆ μ, eigenspace (G : V →ₗ[ℂ] V) μ)ᗮ
  let F : p →L[ℂ] p := (G.comp p.subtypeL).codRestrict p fun x => inv x.2
  have c : Packs F := fun r => (totallyBounded_preimage isUniformEmbedding_subtype_val.isUniformInducing (cpt r)).subset (by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(x : V), by simpa using hx, rfl⟩)
  obtain ⟨μ, v, v0, hv⟩ := one (G := F) (fun x y => sym x y) c
  have b := s.orthogonalComplement_iSup_eigenspaces μ
  exact v0 ((Submodule.mem_bot ℂ).mp (b ▸ mem_eigenspace_iff.mpr hv))

/-- On states made of sharp values of size at least `c`, the quantity is at least `c` in size. -/
theorem away (sym : ∀ x y, ⟪G x, y⟫_ℂ = ⟪x, G y⟫_ℂ) {c : ℝ} (c0 : 0 < c) {v : V} (hv : v ∈ ⨆ μ : {μ : ℂ // c ≤ ‖μ‖}, eigenspace (G : V →ₗ[ℂ] V) μ) : c * ‖v‖ ≤ ‖G v‖ := by
  have s : (G : V →ₗ[ℂ] V).IsSymmetric := sym
  have o := s.orthogonalFamily_eigenspaces.comp (Subtype.val_injective (p := fun μ : ℂ => c ≤ ‖μ‖))
  obtain ⟨l, hl, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hv
  have n1 := o.norm_sum (fun i => ⟨l i, hl i⟩) l.support
  have n2 := o.norm_sum (fun i => i.1 • ⟨l i, hl i⟩) l.support
  change ‖∑ i ∈ l.support, l i‖ ^ 2 = ∑ i ∈ l.support, ‖l i‖ ^ 2 at n1
  change ‖∑ i ∈ l.support, i.1 • l i‖ ^ 2 = ∑ i ∈ l.support, ‖i.1 • l i‖ ^ 2 at n2
  have e : G (l.sum fun _ x => x) = ∑ i ∈ l.support, i.1 • l i := by
    rw [Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => mem_eigenspace_iff.mp (hl i)
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp ?_
  rw [e, n2, mul_pow, Finsupp.sum, n1, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_pow, norm_smul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right i.2 (norm_nonneg _)) 2

/-- **Only finitely many independent states have sharp values away from zero.** -/
theorem few [CompleteSpace V] (sym : ∀ x y, ⟪G x, y⟫_ℂ = ⟪x, G y⟫_ℂ) (cpt : Packs G) {c : ℝ} (c0 : 0 < c) : FiniteDimensional ℂ (⨆ μ : {μ : ℂ // c ≤ ‖μ‖}, eigenspace (G : V →ₗ[ℂ] V) μ : Submodule ℂ V) := by
  by_contra h
  obtain ⟨r, x, -, hx, apart⟩ := exists_seq_norm_le_one_le_norm_sub h
  obtain ⟨y, φ, hφ, hy⟩ := cpt.part (x := fun n => (x n : V)) hx
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hy.cauchySeq c c0
  have a := hN (N + 1) (Nat.le_succ N)
  rw [dist_eq_norm] at a
  rw [← map_sub] at a
  have b := away sym c0 (x (φ (N + 1)) - x (φ N)).2
  have d := apart (hφ.injective.ne (Nat.succ_ne_self N))
  rw [← Submodule.coe_norm] at b
  exact absurd a (not_lt.mpr ((le_mul_of_one_le_right c0.le d).trans b))

#print axioms Packs.part
#print axioms gap
#print axioms one
#print axioms complete
#print axioms away
#print axioms few
end Sharpstates
