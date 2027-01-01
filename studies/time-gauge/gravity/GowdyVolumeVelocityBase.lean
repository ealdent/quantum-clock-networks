import GowdyVolumeLocal
import GowdyVolumeProduct
import GowdyVolumeMult

/-! # Velocity and the generator commutator on its full domain -/
noncomputable section
namespace ADM.Gowdy.VolumeVelocity
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory Set VolumeFlow VolumeProp VolumeTrace VolumeCrossing
open VolumeChart VolumeCurrent VolumeUnitary ArealWindow
open scoped InnerProductSpace ENNReal
variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  {A : Model E} (G : Factor A F)
open VolumeLocal VolumeLocalClosed VolumeMult VolumeBlock
open scoped BoundedContinuousFunction
variable {X Y U V : Data G} {f g : ℝ →ᵇ ℂ}

/-- Velocity of log area per unit log volume in the two-component representation. -/
def speed : Data G →L[ℂ] Data G := (α : ℂ)⁻¹ • top G

theorem speed_ae (X : Data G) :
    ⇑(speed G X).val =ᵐ[volume] fun b =>
      WithLp.toLp 2 ((α : ℂ)⁻¹ • (X.val b).ofLp.1,(0:F)) := by
  filter_upwards [Lp.coeFn_smul ((α : ℂ)⁻¹) (top G X).val,top_ae G X] with b hb ht
  change ((α : ℂ)⁻¹ • (top G X).val) b = _
  rw [hb,Pi.smul_apply,ht]
  simp [← WithLp.toLp_smul]

theorem rhs_ae (X Y : Data G) (f g : ℝ →ᵇ ℂ) :
    ⇑(weight G f Y - Complex.I • weight G g (speed G X)).val =ᵐ[volume] fun b =>
      WithLp.toLp 2 (f b • (Y.val b).ofLp.1 -
        Complex.I • g b • (α : ℂ)⁻¹ • (X.val b).ofLp.1, f b • (Y.val b).ofLp.2) := by
  let V := weight G g (speed G X)
  filter_upwards [Lp.coeFn_sub (weight G f Y).val (Complex.I • V.val),
    Lp.coeFn_smul Complex.I V.val,weight_ae G g (speed G X),speed_ae G X,
    weight_ae G f Y] with b h₁ h₂ h₃ h₄ h₅
  change ((weight G f Y).val - Complex.I • V.val) b = _
  change V.val b = _ at h₃
  rw [h₁,Pi.sub_apply,h₂,Pi.smul_apply,h₃,h₄,h₅]
  apply WithLp.ofLp_injective
  ext <;> simp

private theorem rate_smul (b : ℝ) (r s : ℂ) (x y : Fibre E F) :
    r • rate G b x y + s • x.ofLp.1 =
      rate G b (r • x) (WithLp.toLp 2 (r • y.ofLp.1 -
        Complex.I • s • (α : ℂ)⁻¹ • x.ofLp.1, r • y.ofLp.2)) := by
  have h : (α : ℂ) ≠ 0 := by exact_mod_cast α_pos.ne'
  simp only [rate, WithLp.ofLp_smul, WithLp.ofLp_toLp, Prod.smul_fst, Prod.smul_snd,
    map_smul, smul_sub, smul_add, smul_smul]
  rw [show Complex.I * (α:ℂ) * (Complex.I * (s * (α:ℂ)⁻¹)) = -s by
    calc
      _ = Complex.I * Complex.I * s * ((α:ℂ) * (α:ℂ)⁻¹) := by ring
      _ = _ := by rw [Complex.I_mul_I,mul_inv_cancel₀ h]; ring]
  module

/-- Multiplication preserves the whole domain. The commutator extends boundedly. -/
theorem commutator (h : Local G X Y) (hd : ∀ t, HasDerivAt f (g t) t) :
    Local G (weight G f X) (weight G f Y - Complex.I • weight G g (speed G X)) := by
  constructor
  · filter_upwards [h.1,weight_ae G f X,rhs_ae G X Y f g] with b hb hx hy
    rw [hx,hy]
    simp only [WithLp.ofLp_smul,WithLp.ofLp_toLp,Prod.smul_fst,map_smul,hb]
    exact smul_comm _ _ _
  · refine (h.2.smul hd g.continuous).congr ?_ ?_
    · filter_upwards [weight_ae G f X] with b hb
      rw [hb]
      rfl
    · filter_upwards [weight_ae G f X,rhs_ae G X Y f g] with b hx hy
      rw [hx,hy]
      exact rate_smul G b (f b) (g b) (X.val b) (Y.val b)

#print axioms speed
#print axioms speed_ae
#print axioms rhs_ae
#print axioms commutator

end ADM.Gowdy.VolumeVelocity
