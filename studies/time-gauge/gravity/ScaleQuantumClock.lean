import ScaleQuantumObservable
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # A local clock from one fixed preparation and one fixed projection

A bare basis input has no first-order population response. Balanced
inputs with relative phase 1 and i read the two quadratures of a single
off-diagonal entry. One of them suffices on an entire neighborhood, with
a quantitative lower bound on probability separation.
-/
noncomputable section

namespace ADM.Quantum.ScaleQuantum
open Set Filter ComplexConjugate
open scoped Topology ContDiff InnerProductSpace

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {H : ℝ → ι → ι → ℂ} {J K : Set ℝ} {κ s t : ℝ}
variable {ψ φ : ℝ → State ι}

variable {p q : ι}

/-- Equal amplitudes, with relative phase z when ‖z‖ = 1. -/
def balanced (p q : ι) (z : ℂ) : State ι :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket p + z • ket q)

theorem balanced_apply (hpq : p ≠ q) (z : ℂ) :
    balanced p q z p = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  simp [balanced, ket_apply, hpq]

theorem balanced_unit (hpq : p ≠ q) {z : ℂ} (hz : ‖z‖ = 1) : ‖balanced p q z‖ = 1 := by
  have h : ⟪ket p, z • ket q⟫_ℂ = 0 := by rw [inner_smul_right, inner_ket, ket_apply,
    if_neg hpq, mul_zero]
  have hn : ‖ket p + z • ket q‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), pow_two,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h, norm_smul,
      norm_ket, norm_ket, hz]
    norm_num
  rw [balanced, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), hn, inv_mul_cancel₀ (by positivity)]

private theorem half_sq : ((Real.sqrt 2)⁻¹) ^ 2 = 1 / 2 := by
  rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]

theorem probability_balanced (hpq : p ≠ q) (z : ℂ) : probability p (balanced p q z) = 1 / 2 := by
  rw [probability, balanced_apply hpq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), half_sq]

theorem hamiltonian_balanced (A : ι → ι → ℂ) (p q : ι) (z : ℂ) :
    hamiltonian A (balanced p q z) p =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (A p p + z * A p q) := by
  rw [balanced, map_smul, map_add, map_smul]
  change _ * (hamiltonian A (ket p) p + z * hamiltonian A (ket q) p) = _
  rw [hamiltonian_ket, hamiltonian_ket]

/-- A nonzero initial slope of a C¹ reading controls the entire local
inverse, including comparisons of two times neither of which is s. -/
private theorem local_separation {f : ℝ → ℝ} {d : ℝ} (ho : IsOpen J) (hs : s ∈ J)
    (hC : ContDiffOn ℝ 1 f J) (hd : HasDerivAt f d s) (hne : d ≠ 0) :
    ∃ ε > 0, Ioo (s - ε) (s + ε) ⊆ J ∧
      (∀ u ∈ Ioo (s - ε) (s + ε), ∀ v ∈ Ioo (s - ε) (s + ε),
        |d| / 2 * |u - v| ≤ |f u - f v|) ∧ InjOn f (Ioo (s - ε) (s + ε)) := by
  have hcont := ((hC.continuousOn_deriv_of_isOpen ho le_rfl).continuousAt
    (ho.mem_nhds hs)).abs
  have h0 : 0 < |d| := abs_pos.mpr hne
  have h1 : |d| / 2 < |deriv f s| := by rw [hd.deriv]; exact half_lt_self h0
  have he : ∀ᶠ u in 𝓝 s, u ∈ J ∧ |d| / 2 < |deriv f u| :=
    (ho.eventually_mem hs).and (hcont.tendsto.eventually (lt_mem_nhds h1))
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhds_iff.mp he
  rw [Real.ball_eq_Ioo] at h
  let D := Ioo (s - ε) (s + ε)
  have hsub : D ⊆ J := fun _ hu => (h hu).1
  have hlt (u : ℝ) (hu : u ∈ D) (v : ℝ) (hv : v ∈ D) (huv : u < v) :
      |d| / 2 * |v - u| ≤ |f v - f u| := by
    have hI : Icc u v ⊆ D := fun _ hw => ⟨hu.1.trans_le hw.1, hw.2.trans_lt hv.2⟩
    obtain ⟨c, hc, hc'⟩ := exists_deriv_eq_slope f huv
      (hC.continuousOn.mono (hI.trans hsub))
      ((hC.differentiableOn le_rfl).mono (Ioo_subset_Icc_self.trans (hI.trans hsub)))
    have hb := (h (hI (Ioo_subset_Icc_self hc))).2
    rw [hc', abs_div] at hb
    exact (le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr huv.ne'))).mp hb.le
  have hsep (u : ℝ) (hu : u ∈ D) (v : ℝ) (hv : v ∈ D) :
      |d| / 2 * |u - v| ≤ |f u - f v| := by
    rcases lt_trichotomy u v with hlt' | rfl | hgt
    · rw [abs_sub_comm u v, abs_sub_comm (f u) (f v)]
      exact hlt u hu v hv hlt'
    · simp
    · exact hlt v hv u hu hgt
  refine ⟨ε, hε, hsub, hsep, ?_⟩
  intro u hu v hv eq
  by_contra hne'
  have hb := hsep u hu v hv
  rw [eq, sub_self, abs_zero] at hb
  exact (mul_pos (half_pos h0) (abs_pos.mpr (sub_ne_zero.mpr hne'))).not_ge hb

namespace Window
variable (W : Window H J)

/-- Interference converts the selected matrix quadrature into an exact
first-order probability slope. In particular z=1 reads Im and z=i reads Re. -/
theorem balanced_hasDerivAt (κ : ℝ) (hs : s ∈ J) (hpq : p ≠ q) (z : ℂ) :
    HasDerivAt (fun u => probability p (W.U κ u s (balanced p q z)))
      (κ * (z * H s p q).im) s := by
  refine (W.probability_initial κ hs (balanced p q z) p).congr_deriv ?_
  rw [hamiltonian_balanced, balanced_apply hpq, Complex.conj_ofReal,
    Complex.im_mul_ofReal, Complex.im_ofReal_mul, Complex.add_im,
    Complex.conj_eq_iff_im.mp (W.hermitian s hs p p).symm, zero_add]
  calc
    _ = 2 * κ * ((Real.sqrt 2)⁻¹ ^ 2) * (z * H s p q).im := by ring
    _ = _ := by rw [half_sq]; ring

theorem quadratures (κ : ℝ) (hs : s ∈ J) (hpq : p ≠ q) :
    HasDerivAt (fun u => probability p (W.U κ u s (balanced p q 1))) (κ * (H s p q).im) s ∧
    HasDerivAt (fun u => probability p (W.U κ u s (balanced p q Complex.I))) (κ * (H s p q).re) s := by
  constructor
  · simpa only [one_mul] using W.balanced_hasDerivAt κ hs hpq 1
  · simpa only [Complex.I_mul_im] using W.balanced_hasDerivAt κ hs hpq Complex.I

/-- A choice from two predetermined inputs, with the effect p held fixed.
For all pairs of times in the neighborhood the probability separation is
at least half the initial absolute slope times the time separation. -/
theorem balanced_clock (hκ : κ ≠ 0) (hs : s ∈ J) (hpq : p ≠ q) (hne : H s p q ≠ 0) :
    ∃ z : ℂ, (z = 1 ∨ z = Complex.I) ∧ ‖balanced p q z‖ = 1 ∧
      (κ * (z * H s p q).im) ≠ 0 ∧
      ∃ ε > 0, Ioo (s - ε) (s + ε) ⊆ J ∧
        (∀ u ∈ Ioo (s - ε) (s + ε), ∀ v ∈ Ioo (s - ε) (s + ε),
          |κ * (z * H s p q).im| / 2 * |u - v| ≤
            |probability p (W.U κ u s (balanced p q z)) -
              probability p (W.U κ v s (balanced p q z))|) ∧
        InjOn (fun u => probability p (W.U κ u s (balanced p q z))) (Ioo (s - ε) (s + ε)) := by
  have hex : ∃ z : ℂ, (z = 1 ∨ z = Complex.I) ∧ (z * H s p q).im ≠ 0 := by
    by_cases h : (H s p q).im = 0
    · refine ⟨Complex.I, Or.inr rfl, ?_⟩
      rw [Complex.I_mul_im]
      exact fun e => hne (Complex.ext e h)
    · exact ⟨1, Or.inl rfl, by rwa [one_mul]⟩
  obtain ⟨z, hz, hn⟩ := hex
  have hu : ‖z‖ = 1 := hz.elim (fun e => e.symm ▸ norm_one) (fun e => e.symm ▸ Complex.norm_I)
  have hd := W.balanced_hasDerivAt κ hs hpq z
  have hd' := mul_ne_zero hκ hn
  exact ⟨z, hz, balanced_unit hpq hu, hd', local_separation W.isOpen hs
    (W.probability_C1 κ hs (balanced p q z) p) hd hd'⟩

/-- One fixed normalized preparation and one fixed coordinate effect give
an injective probability reading on an open interval about s. -/
theorem clock (hκ : κ ≠ 0) (hs : s ∈ J) (hpq : p ≠ q) (hne : H s p q ≠ 0) :
    ∃ x : State ι, ‖x‖ = 1 ∧ ∃ ε > 0, Ioo (s - ε) (s + ε) ⊆ J ∧
      InjOn (fun u => probability p (W.U κ u s x)) (Ioo (s - ε) (s + ε)) := by
  obtain ⟨z, _, hu, _, ε, hε, hsub, _, hinj⟩ := W.balanced_clock hκ hs hpq hne
  exact ⟨balanced p q z, hu, ε, hε, hsub, hinj⟩

end Window
#print axioms balanced_unit
#print axioms Window.quadratures
#print axioms Window.balanced_clock
#print axioms Window.clock
end ADM.Quantum.ScaleQuantum
