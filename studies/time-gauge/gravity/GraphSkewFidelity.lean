import GraphSkewTime

/-! # A probability loss that cannot be removed by a phase -/
noncomputable section
namespace ADM.GraphKinematics.Skew
open Filter MeasureTheory Finset
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000
set_option maxRecDepth 2400

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} {l : Filter ι} {f g : ι → E} {z : E} {r : ι → ℝ} {a : ℂ}

def loss (x y : E) := 1 - ‖⟪x,y⟫_ℂ‖ ^ 2

theorem loss_eq {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    loss x y = ‖x-y‖ ^ 2 - ‖⟪x-y,y⟫_ℂ‖ ^ 2 := by
  rw [loss,inner_sub_left,inner_self_eq_norm_sq_to_K,hy, norm_sub_sq (𝕜:=ℂ),
    hx,hy,RCLike.re_to_complex,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [one_pow,RCLike.ofReal_one,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im]
  ring

theorem scaled_loss {x y : E} (t : ℝ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    loss x y / t^2 = ‖t⁻¹ • (x-y)‖ ^ 2 - ‖⟪t⁻¹ • (x-y),y⟫_ℂ‖ ^ 2 := by
  rw [loss_eq hx hy,← Complex.coe_smul,inner_smul_left,norm_mul,RCLike.norm_conj,
    norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,inv_pow,div_eq_mul_inv]
  ring

theorem direction (ht : Tendsto (fun i => ‖f i‖) l atTop)
    (he : Tendsto (fun i => ⟪f i,z⟫_ℂ) l (𝓝 a)) (hg : Tendsto g l (𝓝 z)) :
    Tendsto (fun i => ‖⟪f i,g i⟫_ℂ‖ / ‖f i‖) l (𝓝 0) := by
  have hm := (he.norm.div_atTop ht).add (hg.sub_const z).norm
  rw [sub_self,norm_zero,add_zero] at hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm
    (Eventually.of_forall fun i => by positivity) ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  rw [div_le_iff₀ hi,add_mul,div_mul_cancel₀ _ hi.ne',mul_comm ‖g i - z‖]
  calc
    _ = ‖⟪f i,z⟫_ℂ + ⟪f i,g i-z⟫_ℂ‖ := by rw [← inner_add_right,add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl (norm_inner_le_norm _ _))

theorem fidelity (hf : ∀ i, ‖f i‖ = 1) (hg : ∀ i, ‖g i‖ = 1)
    (ht : Tendsto (fun i => ‖(r i)⁻¹ • (f i - g i)‖) l atTop)
    (he : Tendsto (fun i => ⟪(r i)⁻¹ • (f i - g i),z⟫_ℂ) l (𝓝 a))
    (hk : Tendsto g l (𝓝 z)) :
    Tendsto (fun i => loss (f i) (g i) / (r i)^2) l atTop := by
  have hc := (direction ht he hk).pow 2
  have hb := hc.const_sub 1
  norm_num at hb
  refine (hb.pos_mul_atTop one_pos (ht.atTop_mul_atTop₀ ht)).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with i hi
  rw [scaled_loss _ (hf i) (hg i),← pow_two,div_pow,sub_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero _ hi.ne')]

#print axioms loss_eq
#print axioms scaled_loss
#print axioms direction
#print axioms fidelity

end ADM.GraphKinematics.Skew
