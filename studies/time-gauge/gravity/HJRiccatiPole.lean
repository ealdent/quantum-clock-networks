import HJRiccatiBranches

/-! # The real pole of the even solution

A zero of the denominator is simple and the quotient has a nonzero
residue. No finite value can repair the pole, even from one side.
-/
noncomputable section
namespace ADM.Quantum.HJ.Riccati
open Filter Set
open scoped Topology Real
set_option maxHeartbeats 550000

variable {d : ℂ} {p : ℝ}

theorem nonsingular_pair (d : ℂ) (z : ℝ) :
    A d z * Real.cos z - B d z * Real.sin z = 1 := by
  unfold A B
  calc
    _ = (Real.sin z:ℂ)^2 + (Real.cos z:ℂ)^2 := by ring
    _ = _ := by rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      Real.sin_sq_add_cos_sq, Complex.ofReal_one]

theorem simple_zero (h : u d p = 0) : (p:ℂ) ≠ 0 ∧ A d p ≠ 0 := by
  have hp : (p:ℂ) ≠ 0 := by
    intro e
    rw [Complex.ofReal_eq_zero.mp e, u_zero] at h
    exact one_ne_zero h
  refine ⟨hp, ?_⟩
  intro e
  rw [u, e, zero_sub, neg_eq_zero] at h
  have b := (mul_eq_zero.mp h).resolve_left hp
  have c := nonsingular_pair d p
  rw [e, b, zero_mul, zero_mul, sub_zero] at c
  exact zero_ne_one c

theorem residue (h : u d p = 0) :
    Tendsto (fun x : ℝ => ((x:ℂ) - p) * y d x) (𝓝[≠] p) (𝓝 (p:ℂ)) := by
  obtain ⟨hp,ha⟩ := simple_zero h
  have hnum := (((dz p).pow 2).mul (dA d p)).continuousAt.tendsto
  have hden := hasDerivAt_iff_tendsto_slope.mp (du d p)
  have hlim := (hnum.mono_left nhdsWithin_le_nhds).div hden (mul_ne_zero hp ha)
  have e : (p:ℂ)^2 * A d p / (p * A d p) = (p:ℂ) := by field_simp
  change Tendsto _ _ (𝓝 ((p:ℂ)^2 * A d p / (p * A d p))) at hlim
  rw [e] at hlim
  refine hlim.congr' (Eventually.of_forall ?_)
  intro x
  change (x:ℂ)^2 * A d x / slope (u d) p x = ((x:ℂ) - p) * y d x
  rw [slope_def_module, h, sub_zero, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_sub, y, div_eq_mul_inv, mul_inv_rev, inv_inv, div_eq_mul_inv]
  ring

theorem no_finite_limit (h : u d p = 0) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[≠] p)
    (c : ℂ) : ¬ Tendsto (y d) l (𝓝 c) := by
  intro hc
  have e := ((((dz p).continuousAt.tendsto).mono_left
    (hl.trans nhdsWithin_le_nhds)).sub_const (p:ℂ)).mul hc
  rw [sub_self, zero_mul] at e
  exact (simple_zero h).1 (tendsto_nhds_unique ((residue h).mono_left hl) e)

theorem no_continuous_extension (h : u d p = 0) (Y : ℝ → ℂ)
    (he : Y =ᶠ[𝓝[≠] p] y d) : ¬ ContinuousAt Y p := by
  intro hc
  exact no_finite_limit h le_rfl (Y p) ((hc.tendsto.mono_left nhdsWithin_le_nhds).congr' he)

theorem even_zero : ∃ p ∈ Ioo (π/2) π, u 0 p = 0 := by
  let F (z : ℝ) := Real.cos z + z * Real.sin z
  have hc : Continuous F := Real.continuous_cos.add (continuous_id.mul Real.continuous_sin)
  have h : (0:ℝ) ∈ Ioo (F π) (F (π/2)) := by
    simp only [F, mem_Ioo, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two,
      Real.sin_pi_div_two, mul_zero, mul_one, zero_add, add_zero]
    exact ⟨neg_one_lt_zero, Real.pi_div_two_pos⟩
  have e : π/2 ≤ π := by linarith [Real.pi_pos]
  obtain ⟨x,hx,hx0⟩ := intermediate_value_Ioo' e hc.continuousOn h
  refine ⟨x,hx,?_⟩
  rw [u_formula, zero_mul, add_zero, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  exact congrArg Complex.ofReal hx0 |>.trans Complex.ofReal_zero

theorem even_pole : ∃ p ∈ Ioo (π/2) π, u 0 p = 0 ∧
    Tendsto (fun x : ℝ => ((x:ℂ) - p) * y 0 x) (𝓝[≠] p) (𝓝 (p:ℂ)) ∧
    ∀ c : ℂ, ¬ Tendsto (y 0) (𝓝[<] p) (𝓝 c) := by
  obtain ⟨p,hp,h⟩ := even_zero
  exact ⟨p,hp,h,residue h,no_finite_limit h (nhdsLT_le_nhdsNE p)⟩

#print axioms simple_zero
#print axioms residue
#print axioms no_finite_limit
#print axioms no_continuous_extension
#print axioms even_pole
end ADM.Quantum.HJ.Riccati
