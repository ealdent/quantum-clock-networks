import TorusFluctUnit

/-! # From a full Fock trajectory to a reduced even-sector equation -/

noncomputable section
namespace ADM.Quantum.Osgood.Fluct
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000

variable {v : ℝ → Space} {F C : Probe AllMode} {h t a : ℝ}

/-- The complex matrix element need not be real. Use the full bounded operator
on both sides of the ambient Schrödinger equation. -/
theorem unitEntry_deriv (i : AllMode) (n m : ℕ)
    (hv : HasDerivAt v ((-Complex.I / (h:ℂ)) • F.op (v t)) t) :
    HasDerivAt (fun s => unitEntry i (v s) n m)
      ((Complex.I / (h:ℂ)) *
        ⟪v t,(F.op * E i (2*n) (2*m) - E i (2*n) (2*m) * F.op) (v t)⟫_ℂ) t := by
  let B := E i (2*n) (2*m)
  have hd : HasDerivAt (fun s => B (v s))
      (B ((-Complex.I / (h:ℂ)) • F.op (v t))) t :=
    (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hv
  apply (hv.inner ℂ hd).congr_deriv
  have hs : ⟪F.op (v t),B (v t)⟫_ℂ = ⟪v t,F.op (B (v t))⟫_ℂ :=
    F.symmetric.isSymmetric _ _
  change ⟪v t,B ((-Complex.I / (h:ℂ)) • F.op (v t))⟫_ℂ +
    ⟪(-Complex.I / (h:ℂ)) • F.op (v t),B (v t)⟫_ℂ =
    (Complex.I / (h:ℂ)) * ⟪v t,(F.op * B - B * F.op) (v t)⟫_ℂ
  rw [inner_smul_left,map_smul,inner_smul_right,hs,ContinuousLinearMap.sub_apply,
    inner_sub_right,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    map_div₀,map_neg,Complex.conj_I,Complex.conj_ofReal]
  ring

/-- A scaled Taylor bound at time t gives precisely the residual used by
the even-sector hierarchy. The cost is in the units of the original probe. -/
theorem unitEntry_deriv_bound {i : AllMode} {k : ℕ} (hh : 0 < h)
    (hv : HasDerivAt v ((-Complex.I / (h:ℂ)) • F.op (v t)) t)
    (hc : ∀ z, 0 ≤ C.value z)
    (hi : ∀ z w, C.value (Function.update z i w) = C.value z)
    (hf : ∀ z, |F.value z - F.value (Function.update z i 0) -
      (h * lambda a t) * (2 * (z i).im^2)| ≤ (1 + ‖z i‖^k) * C.value z)
    (n m : ℕ) :
    ∃ z : ℂ, HasDerivAt (fun s => unitEntry i (v s) n m) z t ∧
      ‖z - rhs a t (unitEntry i (v t)) n m‖ ≤
        unitCost k n m * (expect C.op (v t) / h) := by
  refine ⟨_,unitEntry_deriv i n m hv,?_⟩
  have hn : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have e : Complex.I * (lambda a t:ℂ) = Complex.I / (h:ℂ) * ((h * lambda a t : ℝ):ℂ) := by
    rw [Complex.ofReal_mul,← mul_assoc,div_mul_cancel₀ _ hn]
  rw [rhs,e,mul_assoc (Complex.I / _),← mul_sub,norm_mul,norm_div,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
  refine (mul_le_mul_of_nonneg_left (unit_commutator_bound hc hi hf n m (v t))
    (by positivity : 0 ≤ 1 / h)).trans_eq ?_
  ring

/- The value of hbar may be a function of the small parameter. This permits
a parametrized family of frames without identifying the two by definition. -/
theorem unitEntry_approx {i : AllMode} {k : ℕ} {T : ℝ}
    {V : ℝ → ℝ → Space} {H G : ℝ → ℝ → Probe AllMode} {hbar : ℝ → ℝ}
    (hb : ∀ u : ℝ, 0 < u → ∀ t, |t| ≤ T → ‖V u t‖ ≤ 1)
    (h0 : ∀ u : ℝ, 0 < u → V u 0 = vacuum.val)
    (hs : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < hbar u ∧ ∀ t, |t| ≤ T →
      HasDerivAt (V u) ((-Complex.I / (hbar u:ℂ)) • (H u t).op (V u t)) t ∧
      (∀ z, 0 ≤ (G u t).value z) ∧
      (∀ z w, (G u t).value (Function.update z i w) = (G u t).value z) ∧
      (∀ z, |(H u t).value z - (H u t).value (Function.update z i 0) -
        (hbar u * lambda a t) * (2 * (z i).im^2)| ≤ (1 + ‖z i‖^k) * (G u t).value z))
    (he : UniformZero (𝓝[>] (0:ℝ)) T (fun u s => expect (G u s).op (V u s) / hbar u)) :
    Approx a T (fun u n m s => unitEntry i (V u s) n m) := by
  refine ⟨fun u hu n m s ht => unitEntry_bound i (hb u hu s ht) n m,?_,?_⟩
  · intro u hu n m
    rw [h0 u hu,unitEntry_initial]
  intro n m ε hε
  have hD := unitCost_nonneg k n m
  have hD' : 0 < unitCost k n m + 1 := by positivity
  filter_upwards [hs,he _ (div_pos hε hD')] with u hu hG s ht
  obtain ⟨hd,hc,hi,hf⟩ := hu.2 s ht
  obtain ⟨z,hz,hz'⟩ := unitEntry_deriv_bound hu.1 hd hc hi hf n m
  refine ⟨z,hz,hz'.trans ?_⟩
  exact (mul_le_mul (le_add_of_nonneg_right zero_le_one) (le_abs_self _)
    (by exact div_nonneg (AntiWick.Infinite.operator_positive _ _ _ hc _) hu.1.le)
    hD'.le).trans ((lt_div_iff₀' hD').mp (hG s ht)).le

#print axioms unitEntry_approx
#print axioms unitEntry_deriv
#print axioms unitEntry_deriv_bound

end ADM.Quantum.Osgood.Fluct
