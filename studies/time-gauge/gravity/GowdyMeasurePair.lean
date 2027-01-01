import GowdyMeasure
import GowdyPairOperator

/-! # Joint position measurement of the sine and cosine tower -/
noncomputable section
namespace ADM.Gowdy.Position₂
open MeasureTheory Set Filter Product Weyl
open scoped ENNReal Topology InnerProductSpace
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 190000

abbrev born {α : Type} [MeasurableSpace α] {μ : Measure α} (f : Lp ℂ 2 μ) : Measure α :=
  Position.born f

def h : Vacuum H₂ := ⟨vacuum₂,vacuum₂_norm⟩

def paired : Position.Chart ((volume : Measure ℝ).prod (volume : Measure ℝ)) := ⟨h,vacuum₂_ne⟩

instance born_vacuum : IsProbabilityMeasure (born vacuum₂) :=
  Position.born_probability _ vacuum₂_norm

instance born_unitary (V : Op H₂) : IsProbabilityMeasure (born (V vacuum₂)) :=
  Position.born_probability _ ((V.norm_map _).trans vacuum₂_norm)

def base : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ => born vacuum₂)

instance base_probability : IsProbabilityMeasure base := by unfold base; infer_instance

abbrev Wave := Lp ℂ 2 base

def observe : Space h →ₗᵢ[ℂ] Wave := paired.observe

theorem observe_ket_ae (f : Word h) (s : Finset ℕ) (hf : ∀ i ∉ s, f.val i = vacuum₂) :
    ⇑(observe (ket f)) =ᵐ[base] fun x => ∏ i ∈ s, f.val i (x i) / vacuum₂ (x i) :=
  paired.observe_ket_ae f s hf

theorem observe_reference :
    ⇑(observe (ket (reference h))) =ᵐ[base] fun _ => 1 :=
  paired.observe_reference

theorem observe_surjective : Function.Surjective observe :=
  paired.observe_surjective

def realization : Space h ≃ₗᵢ[ℂ] Wave := paired.realization

theorem evolved_born (U : ℕ → Op H₂) (hu : Restricted h U) :
    born (observe (implement h U hu (ket (reference h)))) =
    Measure.infinitePi (fun i => born (U i vacuum₂)) :=
  paired.evolved_born U hu

theorem born_ket₂ (f g : H) :
    born (ket₂ f g) = (Position.born f).prod (Position.born g) := by
  unfold born Position.born
  rw [prod_withDensity ((Lp.stronglyMeasurable f).measurable.norm.pow_const 2).ennreal_ofReal
    ((Lp.stronglyMeasurable g).measurable.norm.pow_const 2).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [ket₂_ae f g] with z hz
  simp only [hz,norm_mul,mul_pow,ENNReal.ofReal_mul (sq_nonneg _)]

theorem born_pair (A B : Op H) :
    born (pair A B vacuum₂) = (Position.born (A vacuum)).prod (Position.born (B vacuum)) := by
  rw [vacuum₂,pair_ket₂,born_ket₂]

theorem evolved_pair (A B : ℕ → Op H) (hu : Restricted h (fun i => pair (A i) (B i))) :
    born (observe (implement h _ hu (ket (reference h)))) =
    Measure.infinitePi (fun i =>
      (Position.born (A i vacuum)).prod (Position.born (B i vacuum))) := by
  rw [evolved_born]
  congr 1
  funext i
  exact born_pair _ _

#print axioms realization
#print axioms evolved_born
#print axioms born_pair
#print axioms evolved_pair
end ADM.Gowdy.Position₂
