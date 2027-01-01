import TorusSharpRecover
import TorusSharpJoint

/-! # Weak canonical commutators recovered from independently bounded readouts -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter Set
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (neutral physical_selfAdjoint)
open Osgood (Detector)
open NormalField (Op)
variable {a b k h : ℝ} {i : Fin 5}

variable {x y xq xp yq yp : ↥neutral} {ρ : TorusQuantum.Width} {ha : 0 < a}

theorem scaled_canonical (hh : 0 < h)
    (hxq : Scaled (Q i) (positionScale ρ h) x xq)
    (hxp : Scaled (P h i) (positionScale ρ h)⁻¹ x xp)
    (hyq : Scaled (Q i) (positionScale ρ h) y yq)
    (hyp : Scaled (P h i) (positionScale ρ h)⁻¹ y yp) :
    ⟪xp,yq⟫_ℂ - ⟪xq,yp⟫_ℂ = -Complex.I * (h:ℂ) * ⟪x,y⟫_ℂ := by
  have he := graph_canonical hh.ne' (x:=x) (y:=y) (i:=i) hxq hxp hyq hyp
  have hn := Complex.ofReal_ne_zero.mpr (scale_pos ρ hh).ne'
  simpa only [Complex.ofReal_inv,inv_inv,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,map_inv₀,← mul_assoc,mul_inv_cancel₀ hn,inv_mul_cancel₀ hn,one_mul]
    using he

/-- Each finite commutator is bounded. Its matrix elements recover the
canonical form on the intersection of the two closed domains. -/
theorem decoded_canonical (ha : 0 < a) (hh : 0 < h)
    (hxq : Scaled (Q i) (positionScale ρ h) x xq)
    (hxp : Scaled (P h i) (positionScale ρ h)⁻¹ x xp)
    (hyq : Scaled (Q i) (positionScale ρ h) y yq)
    (hyp : Scaled (P h i) (positionScale ρ h)⁻¹ y yp) :
    let S := sensorQ ha ρ hh i
    let R := sensorP ha ρ hh i
    Tendsto (fun n : ℕ × ℕ => ⟪x,R n.2 (S n.1 y) - S n.1 (R n.2 y)⟫_ℂ)
      (atTop ×ˢ atTop) (𝓝 (-Complex.I * (h:ℂ) * ⟪x,y⟫_ℂ)) := by
  have hq := recover_Q ha ρ hh i
  have hp := recover_P ha ρ hh i
  have hv := (((hp.limit _ _).mp hxp).comp (tendsto_snd (f:=atTop (α:=ℕ)))).inner
    (𝕜:=ℂ) (((hq.limit _ _).mp hyq).comp tendsto_fst)
  have hw := (((hq.limit _ _).mp hxq).comp (tendsto_fst (g:=atTop (α:=ℕ)))).inner
    (𝕜:=ℂ) (((hp.limit _ _).mp hyp).comp tendsto_snd)
  rw [← scaled_canonical hh hxq hxp hyq hyp]
  apply (hv.sub hw).congr
  rintro ⟨m,n⟩
  dsimp only [Function.comp_def]
  rw [inner_sub_right]
  exact congrArg₂ (· - ·) ((hp.symmetric n).isSymmetric x (sensorQ ha ρ hh i m y))
    ((hq.symmetric m).isSymmetric x (sensorP ha ρ hh i n y))

#print axioms scaled_canonical
#print axioms decoded_canonical

end ADM.Quantum.Sharp.Free
