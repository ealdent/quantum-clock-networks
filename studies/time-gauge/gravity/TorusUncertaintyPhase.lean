import TorusUncertaintySpectral
import DeSitterPhysicalFixed
import GowdyWeylFourier

/-! # Spectral modulation on the paired oscillator carrier -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Uncertainty
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace Real ENNReal
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
namespace Standing
open ADM.Gowdy
open ADM.Gowdy.Weyl (H₂ Unitary₂ phase phase_norm W W_mul W₂ vacuum₂ ket₂ pair_ket₂
  fourier fourier_W)
open ADM.Gowdy.Position₂ (Config observe base)
open ADM.Gowdy.Physical (Sector Local)
open HJ.Flow.DeSitter
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 4096

section Multiply
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {A : Ω → ℝ}

private theorem mem_mod (ha : Measurable A) (v : Lp ℂ 2 μ) :
    MemLp (fun x => phase (A x) * v x) 2 μ := by
  apply (Lp.memLp v).mono ((Weyl.phase_cont.measurable.comp ha).aestronglyMeasurable.mul
    (Lp.aestronglyMeasurable v))
  exact ae_of_all _ fun x => by simp [phase_norm]

def modulate (ha : Measurable A) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun v := (mem_mod ha v).toLp _
  map_add' v w := by
    apply Lp.ext
    filter_upwards [(mem_mod ha (v+w)).coeFn_toLp,Lp.coeFn_add v w,
      Lp.coeFn_add ((mem_mod ha v).toLp _) ((mem_mod ha w).toLp _),
      (mem_mod ha v).coeFn_toLp,(mem_mod ha w).coeFn_toLp] with x h i j a b
    simp only [h,i,j,a,b,Pi.add_apply,mul_add]
  map_smul' c v := by
    apply Lp.ext
    filter_upwards [(mem_mod ha (c • v)).coeFn_toLp,Lp.coeFn_smul c v,
      Lp.coeFn_smul c ((mem_mod ha v).toLp _),(mem_mod ha v).coeFn_toLp] with x h i j a
    simp only [h,i,j,a,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm]
  norm_map' v := by
    change ‖(mem_mod ha v).toLp _‖ = ‖v‖
    rw [Lp.norm_def,Lp.norm_def]
    congr 1
    apply eLpNorm_congr_norm_ae
    filter_upwards [(mem_mod ha v).coeFn_toLp] with x hx
    rw [hx,norm_mul,phase_norm,one_mul]

theorem modulate_ae (ha : Measurable A) (v : Lp ℂ 2 μ) :
    ⇑(modulate ha v) =ᵐ[μ] fun x => phase (A x) * v x := (mem_mod ha v).coeFn_toLp

theorem modulate_char (ha : Measurable A) (t : ℝ) (v : Lp ℂ 2 μ) :
    ⟪v,modulate (measurable_const.mul ha : Measurable (fun x => t*A x)) v⟫_ℂ =
      charFun ((Position.born v).map A) t := by
  rw [L2.inner_def,charFun_apply_real,integral_map ha.aemeasurable (by fun_prop),
    Position.born,integral_withDensity_eq_integral_toReal_smul₀
      (((Lp.stronglyMeasurable v).measurable.norm.pow_const 2).ennreal_ofReal.aemeasurable)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [modulate_ae (measurable_const.mul ha : Measurable (fun x => t*A x)) v]
    with x hx
  have hn : (‖v x‖:ℂ)^2 = ⟪v x,v x⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (v x)).symm
  rw [hx,ENNReal.toReal_ofReal (sq_nonneg _),Complex.real_smul,Complex.ofReal_pow,
    hn,RCLike.inner_apply',RCLike.inner_apply',Weyl.phase,
    Complex.ofReal_mul]
  ring

end Multiply

theorem pair_ae (t : ℝ) (v : H₂) :
    ⇑(W₂ ⟨0,t,0,0⟩ v) =ᵐ[volume.prod volume] fun x => phase (t*x.1) * v x := by
  let F := fun x : ℝ × ℝ => t*x.1
  have hm : Measurable F := measurable_const.mul measurable_fst
  suffices e : W₂ ⟨0,t,0,0⟩ v = modulate hm v by rw [e]; exact modulate_ae hm v
  refine Weyl.ket₂_induction v (P:=fun w => W₂ ⟨0,t,0,0⟩ w = modulate hm w)
    (isClosed_eq (W₂ _).continuous (modulate hm).continuous) ?_ (by simp) ?_ ?_
  · intro x y
    rw [Weyl.W₂,pair_ket₂,Weyl.W_zero]
    apply Lp.ext
    have he : (fun z : ℝ × ℝ => W 0 t x z.1) =ᵐ[volume.prod volume]
        fun z => Weyl.action 0 t x z.1 :=
      Measure.quasiMeasurePreserving_fst.ae_eq_comp (Weyl.W_ae _ _ _)
    filter_upwards [Weyl.ket₂_ae (W 0 t x) y,modulate_ae hm (ket₂ x y),Weyl.ket₂_ae x y,he]
      with z h₁ h₂ h₃ h₄
    simp only [h₁,h₂,h₃,h₄,Weyl.action,F,zero_div,sub_zero,mul_assoc]
  · intro x y hx hy
    rw [map_add,map_add,hx,hy]
  · intro c x hx
    rw [map_smul,map_smul,hx]

#print axioms modulate_char
#print axioms pair_ae
end Standing
end ADM.Quantum.TorusAtlas.Uncertainty
