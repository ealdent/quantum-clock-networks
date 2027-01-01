import Spinnumber
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2

/- **Matter and a turning body have states that never change, near every energy of turning.** The matter has finitely many levels. First only the angular momenta up to a largest one are allowed. Then there are finitely many levels in all, and one of the exact energies lies near `e N` (`near_value`, `cut`). Nothing is left out in the end: if the largest angular momentum grows, a part of these states has a limit, and the limit solves the equation for all angular momenta and has the length one (`there_is`). This needs the bound of `Spinnumber.near_spin`, which says that nothing escapes to large angular momenta. -/
namespace Spinstates
open ContinuousLinearMap Spinnumber Filter Topology
open scoped InnerProductSpace

/-- If a symmetric operator does nearly the same to one state as the number `c`, then it has an exact value near `c`. -/
theorem near_value {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] {T : V →ₗ[ℂ] V} (sym : T.IsSymmetric) {x : V} (x1 : ‖x‖ = 1) {c v : ℝ} (small : ‖T x - (c : ℂ) • x‖ ≤ v) : ∃ (r : ℝ) (u : V), ‖u‖ = 1 ∧ T u = (r : ℂ) • u ∧ |r - c| ≤ v := by
  set b := sym.eigenvectorBasis rfl with hb
  set l := sym.eigenvalues rfl with hl
  have pos : 0 < Module.finrank ℂ V := by
    rw [Module.finrank_pos_iff]
    exact ⟨x, 0, fun e => by rw [e, norm_zero] at x1; exact zero_ne_one x1⟩
  haveI : Nonempty (Fin (Module.finrank ℂ V)) := ⟨⟨0, pos⟩⟩
  obtain ⟨i, -, low⟩ := Finset.exists_min_image Finset.univ (fun i => |l i - c|) Finset.univ_nonempty
  refine ⟨l i, b i, b.orthonormal.1 i, sym.apply_eigenvectorBasis rfl i, ?_⟩
  have part : ∀ k, ⟪b k, T x - (c : ℂ) • x⟫_ℂ = ((l k - c : ℝ) : ℂ) * ⟪b k, x⟫_ℂ := fun k => by
    have e : T (b k) = (l k : ℂ) • b k := sym.apply_eigenvectorBasis rfl k
    rw [inner_sub_right, inner_smul_right, ← sym, e, inner_smul_left, Complex.conj_ofReal]
    push_cast
    ring
  have n1 := b.sum_sq_norm_inner_right x
  have n2 := b.sum_sq_norm_inner_right (T x - (c : ℂ) • x)
  have ge : |l i - c| ^ 2 * ‖x‖ ^ 2 ≤ ‖T x - (c : ℂ) • x‖ ^ 2 := by
    rw [← n1, ← n2, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [part, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (low k (Finset.mem_univ k)) 2) (sq_nonneg _)
  rw [x1, one_pow, mul_one] at ge
  exact (le_of_sq_le_sq ge (norm_nonneg _)).trans small

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- What the energy makes of the part `j` of a state at the angular momentum `i`. -/
noncomputable def kernel (e : ℤ → ℝ) (h d : W →L[ℂ] W) (i j : ℤ) : W →L[ℂ] W := (if j = i then ((e i : ℝ) : ℂ) • (1 : W →L[ℂ] W) + h else 0) + (if j = i - 1 then d else 0) + (if j = i + 1 then d else 0)

theorem kernel_sym {e : ℤ → ℝ} {h d : W →L[ℂ] W} (self : ∀ v w, ⟪h v, w⟫_ℂ = ⟪v, h w⟫_ℂ) (sym : ∀ v w, ⟪d v, w⟫_ℂ = ⟪v, d w⟫_ℂ) (i j : ℤ) (v w : W) : ⟪kernel e h d i j v, w⟫_ℂ = ⟪v, kernel e h d j i w⟫_ℂ := by
  unfold kernel
  by_cases h1 : j = i
  · subst h1
    have a : ¬ j = j - 1 := by omega
    have b : ¬ j = j + 1 := by omega
    simp only [if_true, if_neg a, if_neg b, add_zero, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal, self]
  have h1' : ¬ i = j := fun e => h1 e.symm
  by_cases h2 : j = i - 1
  · have a : ¬ j = i + 1 := by omega
    have b : i = j + 1 := by omega
    have c : ¬ i = j - 1 := by omega
    rw [if_neg h1, if_pos h2, if_neg a, if_neg h1', if_neg c, if_pos b]
    simp only [zero_add, add_zero]
    exact sym v w
  have b : ¬ i = j + 1 := by omega
  by_cases h3 : j = i + 1
  · have c : i = j - 1 := by omega
    rw [if_neg h1, if_neg h2, if_pos h3, if_neg h1', if_pos c, if_neg b]
    simp only [zero_add, add_zero]
    exact sym v w
  · have c : ¬ i = j - 1 := by omega
    rw [if_neg h1, if_neg h2, if_neg h3, if_neg h1', if_neg c, if_neg b]
    simp

/-- The allowed angular momenta. -/
abbrev Few (M : ℕ) : Type := {n : ℤ // n ∈ Finset.Icc (-(M : ℤ)) M}

/-- A state with the allowed angular momenta, written for all of them. -/
noncomputable def wide {M : ℕ} (x : PiLp 2 fun _ : Few M => W) (n : ℤ) : W := if hn : n ∈ Finset.Icc (-(M : ℤ)) M then x ⟨n, hn⟩ else 0

theorem pick {M : ℕ} (x : PiLp 2 fun _ : Few M => W) (B : W →L[ℂ] W) (m : ℤ) : ∑ j : Few M, (if (j : ℤ) = m then B else 0) (x j) = B (wide x m) := by
  unfold wide
  split_ifs with hm
  · rw [Finset.sum_eq_single ⟨m, hm⟩]
    · simp
    · intro j _ ne
      rw [if_neg fun e => ne (Subtype.ext e), ContinuousLinearMap.zero_apply]
    · intro no
      exact absurd (Finset.mem_univ _) no
  · rw [map_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    have ne : ¬ (j : ℤ) = m := fun e => hm (by rw [← e]; exact j.2)
    rw [if_neg ne, ContinuousLinearMap.zero_apply]

/-- The energy, if only the allowed angular momenta count. -/
noncomputable def whole (e : ℤ → ℝ) (h d : W →L[ℂ] W) (M : ℕ) : (PiLp 2 fun _ : Few M => W) →ₗ[ℂ] PiLp 2 fun _ : Few M => W where
  toFun x := WithLp.toLp 2 fun i => ∑ j : Few M, kernel e h d i j (x j)
  map_add' x y := PiLp.ext fun i => by
    show ∑ j : Few M, kernel e h d i j ((x + y) j) = ∑ j : Few M, kernel e h d i j (x j) + ∑ j : Few M, kernel e h d i j (y j)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [PiLp.add_apply, map_add]
  map_smul' c x := PiLp.ext fun i => by
    show ∑ j : Few M, kernel e h d i j ((c • x) j) = c • ∑ j : Few M, kernel e h d i j (x j)
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [PiLp.smul_apply, map_smul]

theorem whole_at (e : ℤ → ℝ) (h d : W →L[ℂ] W) (M : ℕ) (x : PiLp 2 fun _ : Few M => W) (i : Few M) : whole e h d M x i = ((e i : ℝ) : ℂ) • wide x i + acted h d (wide x) i := by
  show ∑ j : Few M, kernel e h d i j (x j) = _
  simp only [kernel, ContinuousLinearMap.add_apply, Finset.sum_add_distrib]
  rw [pick, pick, pick, acted, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
  abel

theorem whole_sym {e : ℤ → ℝ} {h d : W →L[ℂ] W} (self : ∀ v w, ⟪h v, w⟫_ℂ = ⟪v, h w⟫_ℂ) (sym : ∀ v w, ⟪d v, w⟫_ℂ = ⟪v, d w⟫_ℂ) (M : ℕ) : (whole e h d M).IsSymmetric := fun x y => by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  show ∑ i : Few M, ⟪∑ j : Few M, kernel e h d i j (x j), y i⟫_ℂ = ∑ i : Few M, ⟪x i, ∑ j : Few M, kernel e h d i j (y j)⟫_ℂ
  simp only [sum_inner, inner_sum, kernel_sym self sym]
  exact Finset.sum_comm

omit [InnerProductSpace ℂ W] in
theorem wide_size {M : ℕ} (x : PiLp 2 fun _ : Few M => W) : ∑ n ∈ Finset.Icc (-(M : ℤ)) M, ‖wide x n‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, ← Finset.sum_coe_sort]
  exact Finset.sum_congr rfl fun n _ => by rw [wide, dif_pos n.2]

/-- **With a largest angular momentum `M` there is an exact energy near `e N`.** -/
theorem cut [FiniteDimensional ℂ W] [Nontrivial W] (e : ℤ → ℝ) {h d : W →L[ℂ] W} (self : ∀ v w, ⟪h v, w⟫_ℂ = ⟪v, h w⟫_ℂ) (sym : ∀ v w, ⟪d v, w⟫_ℂ = ⟪v, d w⟫_ℂ) {N M : ℕ} (le : N ≤ M) :
    ∃ (E : ℝ) (φ : ℤ → W), |E - e N| ≤ ‖h‖ + 2 * ‖d‖ ∧ ∑ n ∈ Finset.Icc (-(M : ℤ)) M, ‖φ n‖ ^ 2 = 1 ∧ (∀ n ∉ Finset.Icc (-(M : ℤ)) M, φ n = 0) ∧ ∀ n ∈ Finset.Icc (-(M : ℤ)) M, ((E - e n : ℝ) : ℂ) • φ n = acted h d φ n := by
  classical
  obtain ⟨w, w1⟩ := exists_norm_eq W (zero_le_one : (0 : ℝ) ≤ 1)
  have mem : (N : ℤ) ∈ Finset.Icc (-(M : ℤ)) M := by rw [Finset.mem_Icc]; omega
  set x : PiLp 2 fun _ : Few M => W := WithLp.toLp 2 fun j => if (j : ℤ) = N then w else 0 with hx
  have xw : ∀ n : ℤ, wide x n = if n = N then w else 0 := fun n => by
    unfold wide
    split_ifs with h1 h2 h2
    · show (if (n : ℤ) = N then w else 0) = w
      rw [if_pos h2]
    · show (if (n : ℤ) = N then w else 0) = 0
      rw [if_neg h2]
    · exact absurd (h2 ▸ mem) h1
    · rfl
  have x1 : ‖x‖ = 1 := by
    have k := wide_size x
    have t : ∀ n : ℤ, ‖wide x n‖ ^ 2 = if n = N then 1 else 0 := fun n => by
      rw [xw]
      split_ifs
      · rw [w1, one_pow]
      · rw [norm_zero, zero_pow two_ne_zero]
    simp only [t, Finset.sum_ite_eq', if_pos mem] at k
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [← k, one_pow])
  have parts : whole e h d M x - ((e N : ℝ) : ℂ) • x = WithLp.toLp 2 (fun j : Few M => if (j : ℤ) = N then h w else 0) + WithLp.toLp 2 (fun j : Few M => if (j : ℤ) = N + 1 then d w else 0) + WithLp.toLp 2 (fun j : Few M => if (j : ℤ) = N - 1 then d w else 0) := PiLp.ext fun i => by
    rw [PiLp.sub_apply, PiLp.smul_apply, whole_at, acted, xw, xw, xw]
    show ((e i : ℝ) : ℂ) • (if (i : ℤ) = N then w else 0) + (h (if (i : ℤ) = N then w else 0) + d (if (i : ℤ) - 1 = N then w else 0) + d (if (i : ℤ) + 1 = N then w else 0)) - ((e N : ℝ) : ℂ) • (if (i : ℤ) = N then w else 0) = (if (i : ℤ) = N then h w else 0) + (if (i : ℤ) = N + 1 then d w else 0) + (if (i : ℤ) = N - 1 then d w else 0)
    have a : ((i : ℤ) - 1 = N) ↔ ((i : ℤ) = N + 1) := by omega
    have b : ((i : ℤ) + 1 = N) ↔ ((i : ℤ) = N - 1) := by omega
    simp only [a, b, apply_ite h, apply_ite d, map_zero]
    by_cases c : (i : ℤ) = N
    · simp only [c, if_true]
      abel
    · simp only [if_neg c, smul_zero]
      abel
  have one : ∀ (m : ℤ) (v : W), ‖(WithLp.toLp 2 (fun j : Few M => if (j : ℤ) = m then v else 0) : PiLp 2 fun _ : Few M => W)‖ ≤ ‖v‖ := fun m v => by
    refine le_of_sq_le_sq ?_ (norm_nonneg v)
    rw [PiLp.norm_sq_eq_of_L2]
    have t : ∀ j : Few M, ‖(WithLp.toLp 2 (fun j : Few M => if (j : ℤ) = m then v else 0) : PiLp 2 fun _ : Few M => W) j‖ ^ 2 = if (j : ℤ) = m then ‖v‖ ^ 2 else 0 := fun j => by
      show ‖if (j : ℤ) = m then v else 0‖ ^ 2 = _
      split_ifs
      · rfl
      · rw [norm_zero, zero_pow two_ne_zero]
    rw [Finset.sum_congr rfl fun j _ => t j, Finset.sum_coe_sort (Finset.Icc (-(M : ℤ)) M) (fun j : ℤ => if j = m then ‖v‖ ^ 2 else 0), Finset.sum_ite_eq']
    split_ifs
    · exact le_rfl
    · exact sq_nonneg _
  have small : ‖whole e h d M x - ((e N : ℝ) : ℂ) • x‖ ≤ ‖h‖ + 2 * ‖d‖ := by
    have a := h.le_opNorm w
    have b := d.le_opNorm w
    rw [w1, mul_one] at a b
    rw [parts]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((one _ _).trans a) ((one _ _).trans b))) ((one _ _).trans b)).trans (le_of_eq (by ring)))
  obtain ⟨E, u, u1, eq, near⟩ := near_value (whole_sym self sym M) x1 small
  refine ⟨E, wide u, near, by rw [wide_size, u1, one_pow], fun n hn => by rw [wide, dif_neg hn], fun n hn => ?_⟩
  have k := whole_at e h d M u ⟨n, hn⟩
  rw [eq, PiLp.smul_apply] at k
  have k' : (E : ℂ) • wide u n = ((e n : ℝ) : ℂ) • wide u n + acted h d (wide u) n := by rw [← k, wide, dif_pos hn]
  rw [Complex.ofReal_sub, sub_smul, k', add_sub_cancel_left]

/-- **There is a state that never changes near every energy of turning.** Nothing is cut off. -/
theorem there_is [FiniteDimensional ℂ W] [Nontrivial W] {e : ℤ → ℝ} {a : ℝ} (a0 : 0 < a) {N : ℕ} (up : ∀ n : ℤ, a * |(|(n : ℝ)|) - N| ≤ |e n - e N|) {h d : W →L[ℂ] W} (self : ∀ v w, ⟪h v, w⟫_ℂ = ⟪v, h w⟫_ℂ) (sym : ∀ v w, ⟪d v, w⟫_ℂ = ⟪v, d w⟫_ℂ) :
    ∃ (E : ℝ) (φ : ℤ → W), |E - e N| ≤ ‖h‖ + 2 * ‖d‖ ∧ Quiet e h d E φ := by
  classical
  haveI := FiniteDimensional.proper ℂ W
  choose E φ near one out rule using fun M : ℕ => cut e self sym (Nat.le_add_right N M)
  set v := ‖h‖ + 2 * ‖d‖ with hv
  have v0 : 0 ≤ v := by positivity
  have below : ∀ M (T : Finset ℤ), ∑ n ∈ T, ‖φ M n‖ ^ 2 ≤ 1 := fun M T => by
    have k : ∑ n ∈ Finset.Icc (-((N + M : ℕ) : ℤ)) (N + M : ℕ), ‖φ M n‖ ^ 2 = ∑ n ∈ T ∪ Finset.Icc (-((N + M : ℕ) : ℤ)) (N + M : ℕ), ‖φ M n‖ ^ 2 := Finset.sum_subset Finset.subset_union_right fun n _ no => by rw [out M n no, norm_zero, zero_pow two_ne_zero]
    rw [← one M, k]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => sq_nonneg _
  have short : ∀ M n, ‖φ M n‖ ≤ 1 := fun M n => by
    have := below M {n}
    rw [Finset.sum_singleton] at this
    exact (sq_le_one_iff₀ (norm_nonneg _)).mp this
  obtain ⟨C, C0, hC⟩ := near_spin (W := W) a0 (norm_nonneg h) (norm_nonneg d) v0 1
  have far : ∀ M n, ‖φ M n‖ * off N n ^ 1 ≤ C := fun M n => hC e h d (φ M) (E M) (e N) N up (near M) le_rfl le_rfl (short M) (fun n => by
    by_cases hn : n ∈ Finset.Icc (-((N + M : ℕ) : ℤ)) (N + M : ℕ)
    · exact Or.inr (rule M n hn)
    · exact Or.inl (out M n hn)) n
  have comp : IsCompact ((Set.univ.pi fun _ : ℤ => Metric.closedBall (0 : W) 1) ×ˢ Metric.closedBall (e N) v) := (isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  obtain ⟨⟨φ', E'⟩, mem, s, mono, lim⟩ := comp.tendsto_subseq (x := fun M => (φ M, E M)) fun M => ⟨fun n _ => mem_closedBall_zero_iff.mpr (short M n), by rw [mem_closedBall_iff_norm, Real.norm_eq_abs]; exact near M⟩
  have l1 : ∀ n, Tendsto (fun k => φ (s k) n) atTop (𝓝 (φ' n)) := fun n => ((continuous_apply n).tendsto _).comp ((continuous_fst.tendsto _).comp lim)
  have l2 : Tendsto (fun k => E (s k)) atTop (𝓝 E') := (continuous_snd.tendsto _).comp lim
  have part : ∀ T : Finset ℤ, Tendsto (fun k => ∑ n ∈ T, ‖φ (s k) n‖ ^ 2) atTop (𝓝 (∑ n ∈ T, ‖φ' n‖ ^ 2)) := fun T => tendsto_finset_sum _ fun n _ => (l1 n).norm.pow 2
  refine ⟨E', φ', ?_, ⟨?_, fun n => ?_⟩⟩
  · have := mem.2
    rwa [mem_closedBall_iff_norm, Real.norm_eq_abs] at this
  · refine hasSum_of_isLUB_of_nonneg _ (fun _ => sq_nonneg _) ⟨?_, fun u hu => ?_⟩
    · rintro _ ⟨T, rfl⟩
      exact le_of_tendsto' (part T) fun k => below (s k) T
    · refine le_of_forall_pos_le_add fun ε ε0 => ?_
      obtain ⟨S, S0, add⟩ := squares_both
      have sum : Summable fun n : ℤ => C ^ 2 * (off N n ^ 2)⁻¹ := (summable_of_sum_le (fun n => by positivity) (add N)).mul_left _
      obtain ⟨F, hF⟩ := summable_iff_vanishing_norm.mp sum ε ε0
      have each : ∀ k, 1 - ε ≤ ∑ n ∈ F, ‖φ (s k) n‖ ^ 2 := fun k => by
        set I := Finset.Icc (-((N + s k : ℕ) : ℤ)) (N + s k : ℕ) with hI
        have t := hF (I \ F) Finset.sdiff_disjoint
        rw [Real.norm_of_nonneg (Finset.sum_nonneg fun n _ => by positivity)] at t
        have small : ∑ n ∈ I \ F, ‖φ (s k) n‖ ^ 2 ≤ ∑ n ∈ I \ F, C ^ 2 * (off N n ^ 2)⁻¹ := Finset.sum_le_sum fun n _ => by
          have o := off_one N n
          have q := far (s k) n
          rw [pow_one] at q
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), ← mul_pow]
          exact pow_le_pow_left₀ (by positivity) q 2
        have cover : ∑ n ∈ I, ‖φ (s k) n‖ ^ 2 ≤ ∑ n ∈ F ∪ I \ F, ‖φ (s k) n‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (by intro n hn; simp [hn]) fun _ _ _ => sq_nonneg _
        rw [Finset.sum_union Finset.disjoint_sdiff, one (s k)] at cover
        linarith
      have := ge_of_tendsto' (part F) each
      have := hu ⟨F, rfl⟩
      simp only at this
      linarith
  · have left : Tendsto (fun k => ((E (s k) - e n : ℝ) : ℂ) • φ (s k) n) atTop (𝓝 (((E' - e n : ℝ) : ℂ) • φ' n)) := ((Complex.continuous_ofReal.tendsto _).comp (l2.sub_const _)).smul (l1 n)
    have right : Tendsto (fun k => acted h d (φ (s k)) n) atTop (𝓝 (acted h d φ' n)) := (((h.continuous.tendsto _).comp (l1 n)).add ((d.continuous.tendsto _).comp (l1 (n - 1)))).add ((d.continuous.tendsto _).comp (l1 (n + 1)))
    refine tendsto_nhds_unique_of_eventuallyEq left right ?_
    filter_upwards [eventually_ge_atTop n.natAbs] with k hk
    refine rule (s k) n ?_
    have := mono.id_le k
    simp only [id] at this
    rw [Finset.mem_Icc]
    omega

#print axioms near_value
#print axioms kernel_sym
#print axioms pick
#print axioms whole_at
#print axioms whole_sym
#print axioms wide_size
#print axioms cut
#print axioms there_is
end Spinstates
