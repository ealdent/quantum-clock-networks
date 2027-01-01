import GowdyArealCovariantBase
import GowdyArealEnergyAdjoint
import GowdyArealSum

/-! # The two energy channels keep the complete joint state -/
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

open ArealSum
abbrev Packet (E : Type) [NormedAddCommGroup E] := Kin (Kin E)

def mass (l : ℝ) := M (exp l)

theorem mass_cont : Continuous mass := by unfold mass M; fun_prop

theorem channel_joint (σ : Bool) :
    Continuous (fun z : ℝ × Kin E => encode σ (mass z.1) z.2) := by
  have h : Continuous (fun z : ℝ × Kin E => (mass z.1,z.2)) :=
    (mass_cont.comp continuous_fst).prodMk continuous_snd
  exact (encode_joint σ).comp_continuous h fun z => mass_pos z.1

theorem restore_joint (σ : Bool) :
    Continuous (fun z : ℝ × Kin E => decode σ (mass z.1) z.2) := by
  have h : Continuous (fun z : ℝ × Kin E => (mass z.1,z.2)) :=
    (mass_cont.comp continuous_fst).prodMk continuous_snd
  exact (decode_joint σ).comp_continuous h fun z => mass_pos z.1

def channel (σ : Bool) : Packet E →L[ℂ] Packet E :=
  ArealSum.contract (fun l => encode σ (mass l)) (channel_joint σ) (fun l => encode_bound σ (mass l))

def restore (σ : Bool) : Packet E →L[ℂ] Packet E :=
  ArealSum.contract (fun l => decode σ (mass l)) (restore_joint σ) (fun l => decode_bound σ (mass l))

theorem channel_ae (σ : Bool) (x : Packet E) :
    ⇑(channel σ x) =ᵐ[volume] fun l => encode σ (mass l) (x l) :=
  ArealSum.contract_ae (E := Kin E) (fun l => encode σ (mass l)) (channel_joint σ) (fun l => encode_bound σ (mass l)) x

theorem restore_ae (σ : Bool) (x : Packet E) :
    ⇑(restore σ x) =ᵐ[volume] fun l => decode σ (mass l) (x l) :=
  ArealSum.contract_ae (E := Kin E) (fun l => decode σ (mass l)) (restore_joint σ) (fun l => decode_bound σ (mass l)) x

def PositiveBand (y : Packet E) := ∀ᵐ l ∂(volume : Measure ℝ), Positive (y l)

theorem channel_positive (σ : Bool) (x : Packet E) : PositiveBand (channel σ x) := by
  filter_upwards [channel_ae σ x] with l h
  rw [h]
  exact encode_positive σ (mass_pos l) (x l)

theorem reconstruct (x : Packet E) :
    restore true (channel true x) + restore false (channel false x) = x := by
  apply Lp.ext
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [restore_ae true (channel true x),restore_ae false (channel false x),
    channel_ae true x,channel_ae false x] with l ht hf h₁ h₂
  rw [Pi.add_apply,ht,hf,h₁,h₂]
  exact decode_encode_pair (mass_pos l) _

theorem represent {y : Bool → Packet E} (hy : ∀ σ, PositiveBand (y σ)) (σ : Bool) :
    channel σ (restore true (y true) + restore false (y false)) = y σ := by
  apply Lp.ext
  refine (channel_ae σ _).trans ?_
  filter_upwards [Lp.coeFn_add (restore true (y true)) (restore false (y false)),
    restore_ae true (y true),restore_ae false (y false),hy true,hy false]
    with l ha ht hf h₁ h₂
  rw [ha,Pi.add_apply,ht,hf]
  exact encode_decode_pair (mass_pos l) (y := fun s => y s l)
    (by rintro (_|_) <;> assumption) σ

theorem channel_inner (x y : Packet E) :
    ⟪channel true x,channel true y⟫_ℂ + ⟪channel false x,channel false y⟫_ℂ =
      ⟪x,y⟫_ℂ := by
  rw [L2.inner_def,L2.inner_def,L2.inner_def,
    ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  apply integral_congr_ae
  filter_upwards [channel_ae true x,channel_ae true y,channel_ae false x,channel_ae false y]
    with l hx hy hx' hy'
  rw [hx,hy,hx',hy']
  exact inner_sum (mass_pos l) _ _

theorem channel_norm (x : Packet E) :
    ‖channel true x‖^2 + ‖channel false x‖^2 = ‖x‖^2 := by
  rw [←inner_self_eq_norm_sq (𝕜 := ℂ),←inner_self_eq_norm_sq (𝕜 := ℂ),
    ←inner_self_eq_norm_sq (𝕜 := ℂ),←map_add,channel_inner]

#print axioms mass_cont
#print axioms channel_joint
#print axioms restore_joint
#print axioms channel_ae
#print axioms restore_ae
#print axioms channel_positive
#print axioms reconstruct
#print axioms represent
#print axioms channel_inner
#print axioms channel_norm

end ADM.Gowdy.ArealCovariant
