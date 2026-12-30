import ModularTime.NoFeedback

noncomputable section
namespace ModularTime.Depth
open Real
open scoped InnerProductSpace ComplexConjugate

variable {ι H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]

variable {u : ι → H} {v : ι → G} {W : H →ₗᵢ[ℂ] G} {w : G} {b : ι} {d : ℝ}

structure Tilt (u : ι → H) (v : ι → G) (W : H →ₗᵢ[ℂ] G) (w : G) (b : ι) (d : ℝ) : Prop where
  pos : 0 < d
  small : d ≤ 1
  one : ‖w‖ = 1
  orth : ∀ x, ⟪W x,w⟫_ℂ = 0
  rows : ∀ i, i ≠ b → v i = W (u i)
  size : d/2 ≤ ‖⟪v b,w⟫_ℂ‖
  dist : ‖v b-W (u b)‖ ≤ 2*d
  project : ∀ z, ‖⟪W z,v b-W (u b)⟫_ℂ‖ ≤ d^2 * ‖z‖

def inject (u : ι → H) (v : ι → G) (W : H →ₗᵢ[ℂ] G) (w : G) (b : ι) : H →ₗ[ℂ] G where
  toFun x := W x - (⟪v b-W (u b),W x⟫_ℂ / ⟪v b,w⟫_ℂ) • w
  map_add' x y := by simp only [map_add,inner_add_right,add_div,add_smul]; abel
  map_smul' a x := by simp only [map_smul,inner_smul_right,RingHom.id_apply,smul_sub,
    smul_smul,mul_div_assoc]

namespace Tilt
variable (p : Tilt u v W w b d)
include p

theorem rowsExact (i : ι) (x : H) : ⟪v i,inject u v W w b x⟫_ℂ = ⟪u i,x⟫_ℂ := by
  have n : ⟪v b,w⟫_ℂ ≠ 0 := norm_pos_iff.mp (by linarith [p.size,p.pos])
  change ⟪v i,W x - (⟪v b-W (u b),W x⟫_ℂ / ⟪v b,w⟫_ℂ) • w⟫_ℂ = _
  rw [inner_sub_right,inner_smul_right]
  by_cases t : i = b
  · subst i
    rw [div_mul_cancel₀ _ n, inner_sub_left,LinearIsometry.inner_map_map,sub_sub_cancel]
  · rw [p.rows i t,p.orth,mul_zero,sub_zero,LinearIsometry.inner_map_map]

theorem close (x : H) : ‖inject u v W w b x-W x‖ ≤ 2*d*‖x‖ := by
  change ‖W x - (⟪v b-W (u b),W x⟫_ℂ / ⟪v b,w⟫_ℂ) • w - W x‖ ≤ _
  rw [sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,p.one,mul_one,norm_div,side]
  rw [div_le_iff₀ (by linarith [p.size,p.pos] : 0 < ‖⟪v b,w⟫_ℂ‖)]
  have a := p.pos
  linarith [p.project x,mul_le_mul_of_nonneg_left p.size (by positivity : 0 ≤ 2*d*‖x‖)]

theorem full (i : ι) : ‖v i-W (u i)‖ ≤ 2*d := by
  by_cases t : i = b
  · rw [t];exact p.dist
  · rw [p.rows i t,sub_self,norm_zero]; linarith [p.pos]

theorem inside (i : ι) (x : H) : ‖⟪W x,v i-W (u i)⟫_ℂ‖ ≤ (4*d)^2 * ‖x‖ := by
  by_cases t : i = b
  · rw [t]
    exact (p.project x).trans (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg d]) (norm_nonneg _))
  · rw [p.rows i t,sub_self,inner_zero_right,norm_zero];positivity

theorem link (hu : Unit u) (hv : Unit v) :
    Link u v (inject u v W w b) (4*d) := by
  refine ⟨by linarith [p.pos],hu,hv,p.rowsExact,fun i => ?_⟩
  have q := p.close (u i)
  rw [hu i,mul_one] at q
  have h := p.full i
  rw [norm_sub_rev] at h
  exact (norm_sub_le_norm_sub_add_norm_sub _ (W (u i)) _).trans (by linarith)

end Tilt

end ModularTime.Depth

