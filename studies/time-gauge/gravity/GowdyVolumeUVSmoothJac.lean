import GowdyVolumeUVAffine
import GowdyVolumeUVShearEvolve
import GowdyVolumeUVLocalJacobi

/-! # Strong Jacobi equation for the transformed oscillator

Differentiating the normalized geometric series supplies a Hilbert
vector with the transformed row coefficients. Its balanced embedding
solves the canonical coefficient equation. At a vacuum launch the only
nonzero derivative coefficient can occur at occupation one.
-/

noncomputable section
namespace ADM.Gowdy.VolumeUV
open Filter
open scoped Topology InnerProductSpace ComplexConjugate ENNReal
set_option maxHeartbeats 920000
set_option maxRecDepth 3200
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200

def smoothRow (w b : ℝ) (x : Oscillator) (j : ℕ) : ℂ :=
  -Complex.I * (((w:ℂ)*(Real.exp b:ℂ)+(shearRate w b:ℂ)/2)*(j:ℂ)*x j +
    (shearRate w b:ℂ)/4*((j:ℂ)*x (j-1)+((j:ℂ)+1)*x (j+1)))

def SmoothJacobi (w : ℝ) (f : ℝ → Oscillator) (b : ℝ) : Prop :=
  ∃ y : Oscillator, HasDerivAt f y b ∧ ∀ j, y j = smoothRow w b (f b) j

variable {w b : ℝ} {f : ℝ → Oscillator}

theorem SmoothJacobi.coeff (h : SmoothJacobi w f b) (j : ℕ) :
    HasDerivAt (fun t => f t j) (smoothRow w b (f b) j) b := by
  obtain ⟨y,hd,hy⟩ := h
  rw [← hy,← coordinate_apply]
  have he := ((coordinate j).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt b hd
  exact he.congr_of_eventuallyEq (Eventually.of_forall fun t => (coordinate_apply j (f t)).symm)

theorem SmoothJacobi.expansion (h : SmoothJacobi w f b) :
    HasSum (fun j : ℕ => smoothRow w b (f b) j • ket j) (deriv f b) := by
  obtain ⟨y,hd,hy⟩ := h
  rw [hd.deriv]
  refine (lp.hasSum_single ENNReal.ofNat_ne_top y).congr_fun ?_
  intro j
  rw [hy,ket,← lp.single_smul,smul_eq_mul,mul_one]

theorem SmoothJacobi.strong (h : SmoothJacobi w f b) :
    HasDerivAt f (∑' j : ℕ, smoothRow w b (f b) j • ket j) b := by
  rw [h.expansion.tsum_eq]
  obtain ⟨y,hd,_⟩ := h
  rw [hd.deriv]
  exact hd

theorem SmoothJacobi.equation (h : SmoothJacobi w f b) :
    embed (deriv f b) = ((-Complex.I) • Mode.smoothH w b) (embed (f b)) := by
  obtain ⟨y,hd,hy⟩ := h
  rw [hd.deriv,embed,embed,Mode.smooth_generator_diagonal]
  exact congrArg Mode.diagonal (funext hy)

theorem SmoothJacobi.vacuum (h : SmoothJacobi w f b) (hf : f b = ket 0) :
    HasDerivAt f ((-Complex.I * (shearRate w b:ℂ)/4) • ket 1) b := by
  obtain ⟨y,hd,hy⟩ := h
  refine hd.congr_deriv (lp.ext <| funext fun j => ?_)
  rw [hy,hf,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  match j with
  | 0 => simp [smoothRow,ket_apply]
  | 1 => simp [smoothRow,ket_apply]; ring
  | j+2 => simp [smoothRow,ket_apply]

theorem SmoothSystem.jacobi {u v : ℝ → ℂ} (h : SmoothSystem w u v)
    (hd : ‖u b‖^2 - ‖v b‖^2 = 1) :
    SmoothJacobi w (fun t => squeezed (u t) (v t)) b := by
  have hp : 0 < ‖u b‖ := by nlinarith only [hd,norm_nonneg (u b),sq_nonneg ‖v b‖]
  have hu := norm_pos_iff.mp hp
  have hr : ‖v b / u b‖ < 1 := by
    rw [norm_div,div_lt_one hp]
    nlinarith only [hd,hp,norm_nonneg (v b)]
  have h₁ : HasDerivAt (fun t => (u t)⁻¹)
      (-Complex.I * (shearRate w b:ℂ)/4 * (u b)⁻¹ * (v b / u b)) b := by
    have he := (hasDerivAt_const b (1 : ℂ)).div (h.du b) hu
    simp only [Pi.div_def,one_div] at he
    refine he.congr_deriv ?_
    field_simp
    ring
  have h₂ : HasDerivAt (fun t => v t / u t)
      (-Complex.I * ((shearRate w b:ℂ)/4 * (1 + (v b / u b)^2) +
        ((w:ℂ)*(Real.exp b:ℂ)+(shearRate w b:ℂ)/2) * (v b / u b))) b := by
    refine ((h.dv b).div (h.du b) hu).congr_deriv ?_
    field_simp
    ring
  have h₃ := h₁.smul ((geometric_deriv hr).scomp b h₂)
  refine ⟨_,h₃,fun j => ?_⟩
  simp only [lp.coeFn_add,lp.coeFn_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Function.comp_apply,geometric_apply hr,geometricPrime_apply hr,smoothRow,squeezed_apply hd]
  cases j with
  | zero => simp; ring
  | succ j =>
    simp only [Nat.cast_succ,Nat.add_sub_cancel,pow_succ]
    ring

#print axioms smoothRow
#print axioms SmoothJacobi
#print axioms SmoothJacobi.coeff
#print axioms SmoothJacobi.expansion
#print axioms SmoothJacobi.strong
#print axioms SmoothJacobi.equation
#print axioms SmoothJacobi.vacuum
#print axioms SmoothSystem.jacobi

end ADM.Gowdy.VolumeUV
