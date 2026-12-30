import TorusGravitonOpError

/-! # From an ambient Schrödinger path to the paired hierarchy -/

noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc Space vacuum)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {v : ℝ → Space} {F C : Probe AllMode} {h k t T : ℝ} {i : Site}

/-- Differentiate the complex matrix element using the full bounded operator. -/
theorem unitEntry_deriv (i : Site) (n m : ℕ)
    (hv : HasDerivAt v ((-Complex.I / (h:ℂ)) • F.op (v t)) t) :
    HasDerivAt (fun s => unitEntry i (v s) n m)
      ((Complex.I / (h:ℂ)) * ⟪v t,(F.op * E i n m - E i n m * F.op) (v t)⟫_ℂ) t := by
  let U := E i n m
  have hd : HasDerivAt (fun s => U (v s))
      (U ((-Complex.I / (h:ℂ)) • F.op (v t))) t :=
    (U.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hv
  apply (hv.inner ℂ hd).congr_deriv
  have hs : ⟪F.op (v t),U (v t)⟫_ℂ = ⟪v t,F.op (U (v t))⟫_ℂ :=
    F.symmetric.isSymmetric _ _
  change ⟪v t,U ((-Complex.I / (h:ℂ)) • F.op (v t))⟫_ℂ +
    ⟪(-Complex.I / (h:ℂ)) • F.op (v t),U (v t)⟫_ℂ =
    (Complex.I / (h:ℂ)) * ⟪v t,(F.op * U - U * F.op) (v t)⟫_ℂ
  rw [inner_smul_left,map_smul,inner_smul_right,hs,ContinuousLinearMap.sub_apply,
    inner_sub_right,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    map_div₀,map_neg,Complex.conj_I,Complex.conj_ofReal]
  ring

/-- The error is expressed in units of the spectator expectation divided by h. -/
theorem unitEntry_deriv_bound (hh : 0 < h)
    (hv : HasDerivAt v ((-Complex.I / (h:ℂ)) • F.op (v t)) t)
    (hc : ∀ z, 0 ≤ C.value z)
    (hl : ∀ z w, C.value (Function.update z (left i) w) = C.value z)
    (hr : ∀ z w, C.value (Function.update z (right i) w) = C.value z)
    (hf : ∀ z, |F.value z - F.value (erase i z) - h * form k t (z (left i)) (z (right i))| ≤
      (1 + ‖z (left i)‖^4 + ‖z (right i)‖^4) * C.value z)
    (n m : ℕ) :
    ∃ z : ℂ, HasDerivAt (fun s => unitEntry i (v s) n m) z t ∧
      ‖z - rhs k t (unitEntry i (v t)) n m‖ ≤ unitCost n m * (expect C.op (v t) / h) := by
  refine ⟨_,unitEntry_deriv i n m hv,?_⟩
  have hn : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  have e (w : ℂ) : Complex.I * w = Complex.I / (h:ℂ) * ((h:ℂ) * w) := by
    rw [← mul_assoc,div_mul_cancel₀ _ hn]
  rw [← formImage_rhs,e,← mul_sub,norm_mul,norm_div,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hh]
  refine (mul_le_mul_of_nonneg_left (unit_commutator_bound hc hl hr hf n m (v t))
    (by positivity : 0 ≤ 1 / h)).trans_eq ?_
  ring

/-- The small parameter indexing the path and the positive Planck parameter
in its evolution equation may differ. Only the scaled expectation must vanish. -/
theorem unitEntry_approx {V : ℝ → ℝ → Space} {H G : ℝ → ℝ → Probe AllMode} {hbar : ℝ → ℝ}
    (hb : ∀ u : ℝ, 0 < u → ∀ t, |t| ≤ T → ‖V u t‖ ≤ 1)
    (h0 : ∀ u : ℝ, 0 < u → V u 0 = vacuum.val)
    (hs : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < hbar u ∧ ∀ t, |t| ≤ T →
      HasDerivAt (V u) ((-Complex.I / (hbar u:ℂ)) • (H u t).op (V u t)) t ∧
      (∀ z, 0 ≤ (G u t).value z) ∧
      (∀ z w, (G u t).value (Function.update z (left i) w) = (G u t).value z) ∧
      (∀ z w, (G u t).value (Function.update z (right i) w) = (G u t).value z) ∧
      (∀ z, |(H u t).value z - (H u t).value (erase i z) -
        hbar u * form k t (z (left i)) (z (right i))| ≤
        (1 + ‖z (left i)‖^4 + ‖z (right i)‖^4) * (G u t).value z))
    (he : UniformZero (𝓝[>] (0:ℝ)) T (fun u s => expect (G u s).op (V u s) / hbar u)) :
    Approx k T (fun u n m s => unitEntry i (V u s) n m) := by
  refine ⟨fun u hu n m s ht => unitEntry_bound i (hb u hu s ht) n m,?_,?_⟩
  · intro u hu n m
    rw [h0 u hu,unitEntry,E_vacuum]
  intro n m ε hε
  have hD := unitCost_nonneg n m
  have hD' : 0 < unitCost n m + 1 := by positivity
  filter_upwards [hs,he _ (div_pos hε hD')] with u hu hG s ht
  obtain ⟨hd,hc,hl,hr,hf⟩ := hu.2 s ht
  obtain ⟨z,hz,hz'⟩ := unitEntry_deriv_bound hu.1 hd hc hl hr hf n m
  refine ⟨z,hz,hz'.trans ?_⟩
  exact (mul_le_mul (le_add_of_nonneg_right zero_le_one) (le_abs_self _)
    (by exact div_nonneg (AntiWick.Infinite.operator_positive _ _ _ hc _) hu.1.le)
    hD'.le).trans ((lt_div_iff₀' hD').mp (hG s ht)).le

#print axioms unitEntry_deriv
#print axioms unitEntry_deriv_bound
#print axioms unitEntry_approx

end ADM.Quantum.Osgood.Pair
