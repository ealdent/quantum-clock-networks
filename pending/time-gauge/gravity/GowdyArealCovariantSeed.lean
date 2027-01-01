import GowdyArealCovariantDial
import GowdyArealSharp

/-! # One positive energy pulse for an arbitrary normalized radiation and scale state -/
noncomputable section
namespace ADM.Gowdy.ArealCovariant
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open History MeasureTheory ArealHilbert ArealFree ArealEnergy
open ArealMass (M)
open Real
open scoped InnerProductSpace ENNReal
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open ArealFourier

def insertPulse (f : Weyl.H) : E →L[ℂ] Kin E :=
  LinearMap.mkContinuous
    ({ toFun := tensor f
       map_add' := by
        intro x y
        apply Lp.ext
        refine (tensor_ae f (x+y)).trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm
        filter_upwards [tensor_ae f x,tensor_ae f y] with p hx hy
        rw [Pi.add_apply,hx,hy,smul_add]
       map_smul' := by
        intro c x
        apply Lp.ext
        refine (tensor_ae f (c • x)).trans ?_
        refine EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm
        filter_upwards [tensor_ae f x] with p hx
        rw [Pi.smul_apply,hx,RingHom.id_apply,smul_comm] } : E →ₗ[ℂ] Kin E)
    ‖f‖ (fun x => (tensor_norm f x).le)

def seed (f : Weyl.H) : Kin E →L[ℂ] Packet E := (insertPulse f).compLpL 2 volume

theorem seed_ae (f : Weyl.H) (x : Kin E) :
    ⇑(seed f x) =ᵐ[volume] fun l => tensor f (x l) :=
  by
    have hp (v : E) : insertPulse f v = tensor f v := rfl
    have hh := (insertPulse f).coeFn_compLp' x
    exact hh.trans (Eventually.of_forall (fun l => hp (x l)))

theorem seed_norm (f : Weyl.H) (x : Kin E) : ‖seed f x‖ = ‖f‖ * ‖x‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [ArealSum.norm_sq_integral,mul_pow,ArealSum.norm_sq_integral x,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [seed_ae f x] with l hl
  rw [hl,tensor_norm,mul_pow]

theorem seed_positive {f : Weyl.H} (hf : Positive f) (x : Kin E) :
    PositiveBand (seed f x) := by
  filter_upwards [seed_ae f x] with l hl
  rw [hl]
  filter_upwards [hf,tensor_ae f (x l)] with k hk ht
  intro h
  rw [ht,hk h,zero_smul]

theorem seed_cutoff {f : Weyl.H} {K : ℝ}
    (hf : ∀ᵐ k ∂volume, k ∉ Set.Icc 0 K → f k = 0) (x : Kin E) :
    ∀ᵐ l : ℝ, ∀ᵐ k ∂volume, k ∉ Set.Icc 0 K → seed f x l k = 0 := by
  filter_upwards [seed_ae f x] with l hl
  rw [hl]
  filter_upwards [hf,tensor_ae f (x l)] with k hk ht
  intro h
  rw [ht,hk h,zero_smul]

variable [CompleteSpace E]

theorem seed_event {S : Set ℝ} (hS : MeasurableSet S) (f : Weyl.H) (x : Kin E) :
    ArealNested.event hS (ArealReadout.position (seed f x)) =
      seed (ArealWindow.event hS (ArealFourier.fourier.symm f)) x := by
  apply Lp.ext
  refine (ArealNested.event_ae hS _).trans ?_
  refine EventuallyEq.trans ?_ (seed_ae _ _).symm
  filter_upwards [ArealReadout.position_ae (seed f x),seed_ae f x] with l h₁ h₂
  rw [h₁,h₂,inverse_tensor,ArealSharp.event_tensor,fourier_scalar]

#print axioms seed_ae
#print axioms seed_norm
#print axioms seed_positive
#print axioms seed_cutoff
#print axioms seed_event

end ADM.Gowdy.ArealCovariant
