import TorusGravitonOverlapFlux

/-! # Quantitative overlap stability for the squeezed pair hierarchy -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair
open scoped ComplexConjugate
open Finset
variable {k r M ε t : ℝ} {L : ℕ} {v : ℝ → ℂ} {R : ℕ → ℕ → ℝ → ℂ}

theorem overlap_eq_solution (L : ℕ) (v : ℝ → ℂ) (t : ℝ) (X : ℕ → ℕ → ℂ) :
    overlap L (v t) X =
      ∑ n ∈ range L, ∑ m ∈ range L, conj (solution v n m t) * X n m := by
  simp only [overlap, solution, map_mul, map_pow, Complex.conj_ofReal, starRingEnd_self_apply]

theorem overlap_zero_entry (hL : 1 ≤ L) (X : ℕ → ℕ → ℂ) :
    overlap L 0 X = X 0 0 := by
  have hz : 0 ∈ range L := mem_range.mpr hL
  rw [overlap, sum_eq_single_of_mem 0 hz]
  · rw [sum_eq_single_of_mem 0 hz]
    · simp
    · intro m _ hm
      simp [zero_pow hm]
  · intro n _ hn
    simp [zero_pow hn]

private theorem solution_decay (hv : DiskMotion k v) (hvR : ‖v t‖ ≤ r) (n m : ℕ) :
    ‖solution v n m t‖ ≤ r^n ∧ ‖solution v n m t‖ ≤ r^m := by
  have hp (j : ℕ) : ‖v t‖^j ≤ 1 := pow_le_one₀ (norm_nonneg _) (hv.inside t).le
  have hw := sub_nonneg.mpr (hp 2)
  have hw' : 1 - ‖v t‖^2 ≤ 1 := sub_le_self _ (sq_nonneg _)
  simp only [solution, norm_mul, norm_pow, Complex.norm_conj, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hw]
  constructor
  · refine (mul_le_of_le_one_right (by positivity) (hp m)).trans ?_
    exact (mul_le_of_le_one_left (by positivity) hw').trans
      (pow_le_pow_left₀ (norm_nonneg _) hvR _)
  · exact (mul_le_of_le_one_left (by positivity) (mul_le_one₀ hw' (by positivity) (hp n))).trans
      (pow_le_pow_left₀ (norm_nonneg _) hvR _)

/-- Only the entries strictly inside the cut need derivatives. -/
theorem overlap_deriv_bound (hv : DiskMotion k v) (hr : r < 1) (hvR : ‖v t‖ ≤ r)
    (hB : |B k t| ≤ M) (hR : ∀ n m, ‖R n m t‖ ≤ 1)
    (hd : ∀ n m : ℕ, n < L → m < L →
      ∃ d : ℂ, HasDerivAt (R n m) d t ∧
        ‖d - rhs k t (fun i j => R i j t) n m‖ ≤ ε) :
    DifferentiableAt ℝ (fun s => overlap L (v s) (fun n m => R n m s)) t ∧
    ‖deriv (fun s => overlap L (v s) (fun n m => R n m s)) t‖ ≤
      (L : ℝ)^2 * ε + 4 * M * (L : ℝ)^2 * r^(L-1) := by
  let P := fun i j => solution v i j t
  let Q := fun i j => R i j t
  let D := fun i j => deriv (R i j) t
  have hD (n m : ℕ) (hn : n < L) (hm : m < L) :
      HasDerivAt (R n m) (D n m) t ∧ ‖D n m - rhs k t Q n m‖ ≤ ε := by
    obtain ⟨d, h, he⟩ := hd n m hn hm
    dsimp only [D]
    rw [h.deriv]
    exact ⟨h, he⟩
  have hf : HasDerivAt (fun s => overlap L (v s) (fun n m => R n m s))
      (∑ n ∈ range L, ∑ m ∈ range L,
        (conj (rhs k t P n m) * Q n m + conj (P n m) * D n m)) t := by
    simp_rw [overlap_eq_solution]
    refine HasDerivAt.fun_sum fun n hn => HasDerivAt.fun_sum fun m hm => ?_
    have hP : HasDerivAt (fun s => conj (solution v n m s)) (conj (rhs k t P n m)) t :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (hv.solution_deriv n m t)
    exact hP.fun_mul (hD n m (mem_range.mp hn) (mem_range.mp hm)).1
  refine ⟨hf.differentiableAt, ?_⟩
  rw [hf.deriv]
  exact overlap_rhs_bound ((norm_nonneg _).trans hvR) hr.le hB (solution_decay hv hvR)
    hR (fun n m hn hm => (hD n m hn hm).2)

private theorem overlap_segment {k T r M ε t x : ℝ} {L : ℕ} {v : ℝ → ℂ}
    {R : ℕ → ℕ → ℝ → ℂ} (hv : DiskMotion k v) (hinit : v x = 0) (hL : 1 ≤ L)
    (hr : r < 1) (hvR : ∀ s : ℝ, |s| ≤ T → ‖v s‖ ≤ r)
    (hB : ∀ s : ℝ, |s| ≤ T → |B k s| ≤ M)
    (hR : ∀ n m : ℕ, ∀ s : ℝ, |s| ≤ T → ‖R n m s‖ ≤ 1)
    (hd : ∀ n m : ℕ, n < L → m < L → ∀ s : ℝ, |s| ≤ T →
      ∃ d : ℂ, HasDerivAt (R n m) d s ∧
        ‖d - rhs k s (fun i j => R i j s) n m‖ ≤ ε)
    (hx : |x| ≤ T) (ht : |t| ≤ T) {d : ℝ} (hlen : |t-x| ≤ d) :
    ‖overlap L (v t) (fun n m => R n m t) - R 0 0 x‖ ≤
      d * ((L : ℝ)^2 * ε + 4 * M * (L : ℝ)^2 * r^(L-1)) := by
  let f := fun s => overlap L (v s) (fun n m => R n m s)
  let C := (L : ℝ)^2 * ε + 4 * M * (L : ℝ)^2 * r^(L-1)
  have h (s : ℝ) (hs : s ∈ Set.Icc (-T) T) :
      DifferentiableAt ℝ f s ∧ ‖deriv f s‖ ≤ C :=
    overlap_deriv_bound hv hr (hvR s (abs_le.mpr hs)) (hB s (abs_le.mpr hs))
      (fun n m => hR n m s (abs_le.mpr hs)) (fun n m hn hm => hd n m hn hm s (abs_le.mpr hs))
  have hz := abs_le.mp hx
  have hf : f x = R 0 0 x := by
    dsimp only [f]
    rw [hinit, overlap_zero_entry hL]
  have hC : 0 ≤ C := (norm_nonneg _).trans (h x hz).2
  have hi := (convex_Icc (-T) T).norm_image_sub_le_of_norm_deriv_le
    (fun s hs => (h s hs).1) (fun s hs => (h s hs).2) hz (abs_le.mp ht)
  rw [hf, Real.norm_eq_abs, mul_comm C] at hi
  exact hi.trans (mul_le_mul_of_nonneg_right hlen hC)

/-- Arbitrary launch epoch and either order of the endpoints. -/
theorem overlap_from {k T r M ε t x : ℝ} {L : ℕ} {v : ℝ → ℂ}
    {R : ℕ → ℕ → ℝ → ℂ} (hv : DiskMotion k v) (hinit : v x = 0) (hL : 1 ≤ L)
    (hr : r < 1) (hvR : ∀ s : ℝ, |s| ≤ T → ‖v s‖ ≤ r)
    (hB : ∀ s : ℝ, |s| ≤ T → |B k s| ≤ M)
    (hR : ∀ n m : ℕ, ∀ s : ℝ, |s| ≤ T → ‖R n m s‖ ≤ 1)
    (hd : ∀ n m : ℕ, n < L → m < L → ∀ s : ℝ, |s| ≤ T →
      ∃ d : ℂ, HasDerivAt (R n m) d s ∧
        ‖d - rhs k s (fun i j => R i j s) n m‖ ≤ ε)
    (hx : |x| ≤ T) (ht : |t| ≤ T) :
    ‖overlap L (v t) (fun n m => R n m t) - R 0 0 x‖ ≤
      2*T * ((L : ℝ)^2 * ε + 4 * M * (L : ℝ)^2 * r^(L-1)) := by
  refine overlap_segment hv hinit hL hr hvR hB hR hd hx ht ?_
  exact (abs_sub _ _).trans ((add_le_add ht hx).trans_eq (two_mul T).symm)

/-- Uniform finite-cut stability, with no growth factor from the diagonal frequency. -/
theorem overlap_transport {k T r M ε t : ℝ} {L : ℕ} {v : ℝ → ℂ}
    {R : ℕ → ℕ → ℝ → ℂ} (hv : Squeeze k v) (hL : 1 ≤ L)
    (hr : r < 1) (hvR : ∀ s : ℝ, |s| ≤ T → ‖v s‖ ≤ r)
    (hB : ∀ s : ℝ, |s| ≤ T → |B k s| ≤ M)
    (hR : ∀ n m : ℕ, ∀ s : ℝ, |s| ≤ T → ‖R n m s‖ ≤ 1)
    (hd : ∀ n m : ℕ, n < L → m < L → ∀ s : ℝ, |s| ≤ T →
      ∃ d : ℂ, HasDerivAt (R n m) d s ∧
        ‖d - rhs k s (fun i j => R i j s) n m‖ ≤ ε)
    (ht : |t| ≤ T) :
    ‖overlap L (v t) (fun n m => R n m t) - R 0 0 0‖ ≤
      T * ((L : ℝ)^2 * ε + 4 * M * (L : ℝ)^2 * r^(L-1)) := by
  exact overlap_segment hv.diskMotion hv.initial hL hr hvR hB hR hd
    (by rw [abs_zero]; exact (abs_nonneg _).trans ht) ht (by simpa using ht)

#print axioms overlap_from

/-- Uniform finite-cut stability, with no growth factor from the diagonal frequency. -/
theorem overlap_stability {k T r M ε t : ℝ} {L : ℕ} {v : ℝ → ℂ}
    {R : ℕ → ℕ → ℝ → ℂ} (hv : Squeeze k v) (hL : 1 ≤ L)
    (hr : r < 1) (hvR : ∀ s : ℝ, |s| ≤ T → ‖v s‖ ≤ r)
    (hB : ∀ s : ℝ, |s| ≤ T → |B k s| ≤ M)
    (hR : ∀ n m : ℕ, ∀ s : ℝ, |s| ≤ T → ‖R n m s‖ ≤ 1)
    (h0 : R 0 0 0 = 1)
    (hd : ∀ n m : ℕ, n < L → m < L → ∀ s : ℝ, |s| ≤ T →
      ∃ d : ℂ, HasDerivAt (R n m) d s ∧
        ‖d - rhs k s (fun i j => R i j s) n m‖ ≤ ε)
    (ht : |t| ≤ T) :
    ‖overlap L (v t) (fun n m => R n m t) - 1‖ ≤
      T * ((L : ℝ)^2 * ε + 4 * M * (L : ℝ)^2 * r^(L-1)) := by
  simpa only [h0] using overlap_transport hv hL hr hvR hB hR hd ht

#print axioms overlap_transport
#print axioms overlap_deriv_bound
#print axioms overlap_stability

end ADM.Quantum.Osgood.Pair
