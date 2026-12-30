import ForcedWitness
import ForcedResidual

/-! # A finite obstruction before solving the spatial constraints

Only the unit-lapse eigen-equation is tested. The remaining six
strictly positive lapses are used for invariance of the common algebra.
The error estimate does not require a real or bounded eigenvalue. -/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ Weight OrderTest
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 1100000

variable {W : Submodule ℂ Wave} {ℓ : Wave →ₗ[ℂ] ℂ}
  {u : Interaction} {Λ : ℝ} {c : ℂ}

theorem witness_real : RealWave witness := fun z => ⟨_,witness_value z⟩

theorem Ordered.floor (o : Ordered W ℓ) (h : Core u Λ W) :
    4 * (ℓ seed).re ≤ (ℓ (gravK 1 witness)).re := by
  have e : PositiveWave (gravK 1 witness - (4:ℂ) • seed) := by
    intro z
    refine ⟨response z - 4,sub_nonneg.mpr (gap z),?_⟩
    rw [Submodule.coe_sub,Pi.sub_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
      smul_eq_mul,seed_apply,mul_one,image_value]
    norm_num
  have d := nonneg_re (o (W.sub_mem h.image_mem (W.smul_mem _ h.one)) e)
  rw [map_sub,map_smul,smul_eq_mul,Complex.sub_re,Complex.mul_re] at d
  norm_num at d
  linarith

theorem Core.null (h : Core u Λ W) (o : Ordered W ℓ) (s : EigenTest W ℓ u Λ 1 c) :
    ℓ seed = 0 := by
  have e := s.kinetic_zero o h.closed h.witness_mem witness_real
  obtain ⟨r,hr,er⟩ := o h.one fun z => ⟨1,zero_le_one,by simp [seed_apply]⟩
  have a := o.floor h
  rw [er,Complex.ofReal_re,e] at a
  rw [er,show r = 0 by linarith,Complex.ofReal_zero]

theorem Core.no_state (h : Core u Λ W) (o : Ordered W ℓ) (hn : ℓ seed = 1) (c : ℂ) :
    ¬ EigenTest W ℓ u Λ 1 c := by
  intro s
  exact one_ne_zero (hn.symm.trans (h.null o s))

theorem Core.residual_floor (h : Core u Λ W) (o : Ordered W ℓ) (hn : ℓ seed = 1)
    (c : ℂ) (hd : (ℓ (defect u Λ 1 c witness)).re ≤ 4) :
    (4 - (ℓ (defect u Λ 1 c witness)).re)^2 ≤
      (ℓ (potentialError u Λ 1 c)).re * (ℓ (waveMul witness witness)).re := by
  have e := o.floor h
  rw [hn,Complex.one_re,mul_one] at e
  have a := o.residual h.closed c h.witness_mem witness_real
  rw [← neg_sq,neg_sub] at a
  exact le_trans (pow_le_pow_left₀ (sub_nonneg.mpr hd) (sub_le_sub_right e _) 2) a

theorem Core.no_internal (h : Core u Λ W) (l : W →ₗ[ℂ] ℂ)
    (o : ∀ p : W, PositiveWave p.val → Nonneg (l p))
    (hn : l ⟨seed,h.one⟩ = 1) (c : ℂ)
    (s : ∀ p : W, l ⟨H u Λ 1 p.val,h.closed.normal p.property⟩ = c * l p) : False := by
  obtain ⟨q,hq⟩ := l.exists_extend
  have a (p : W) : q p.val = l p := LinearMap.congr_fun hq p
  have b : Ordered W q := by
    intro p hp hr
    change OrderTest.Nonneg (q (⟨p,hp⟩ : W).val)
    rw [a]
    exact o _ hr
  have d : EigenTest W q u Λ 1 c := by
    intro p hp
    change q (⟨_,h.closed.normal hp⟩ : W).val = c * q (⟨_,hp⟩ : W).val
    rw [a,a]
    exact s ⟨_,hp⟩
  exact h.no_state b ((a ⟨_,h.one⟩).trans hn) c d

#print axioms Ordered.floor
#print axioms Core.null
#print axioms Core.no_state
#print axioms Core.residual_floor
#print axioms Core.no_internal
end ADM.Quantum.Forced
