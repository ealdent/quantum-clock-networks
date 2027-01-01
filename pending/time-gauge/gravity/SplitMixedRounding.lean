import SplitMixedRigid

/-! # Bound the transport response with a two-valued profile -/
noncomputable section
namespace ADM.Split.MixTest
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat Transport
open Dispersion (Axial)
open AxialData
variable {n : ℕ} {L B : Stencil n} {a : Cell n → ℝ}

def response (B : Stencil n) (g : Cell n → ℝ) : (Cell n → ℝ) →ₗ[ℝ] ℝ where
  toFun z := mean n (g * B z)
  map_add' x y := by rw [map_add,mul_add,map_add]
  map_smul' c x := by rw [map_smul,mul_smul_comm,map_smul,RingHom.id_apply]

def Binary (a : Cell n → ℝ) : Prop := ∀ x, |a x| = (1:ℝ)/2

def polarity (r : ℝ) : ℝ := if 0 ≤ r then 1/2 else -(1/2)

theorem polarity_abs (r : ℝ) : |polarity r| = 1/2 := by
  unfold polarity
  split <;> norm_num

theorem polarity_gain (r : ℝ) : 2 * (polarity r * r) = |r| := by
  unfold polarity
  split
  · next h => rw [abs_of_nonneg h]; ring
  · next h => rw [abs_of_neg (not_le.mp h)]; ring

def chooseLevels (m : (Cell n → ℝ) →ₗ[ℝ] ℝ) (a : Cell n → ℝ) (x : Cell n) :=
  polarity (m (level a (a x)))

theorem binary_chosen (m : (Cell n → ℝ) →ₗ[ℝ] ℝ) (a : Cell n → ℝ) :
    Binary (chooseLevels m a) := fun _ => polarity_abs _

theorem axial_chosen (m : (Cell n → ℝ) →ₗ[ℝ] ℝ) (ha : Axial a) :
    Axial (chooseLevels m a) := by
  intro x y e
  rw [chooseLevels,chooseLevels,ha x y e]

theorem chosen_value (m : (Cell n → ℝ) →ₗ[ℝ] ℝ) (a : Cell n → ℝ) :
    2 * m (chooseLevels m a) = ∑ r ∈ univ.image a, |m (level a r)| := by
  have he : chooseLevels m a =
      ∑ r ∈ univ.image a, polarity (m (level a r)) • level a r := by
    funext x
    have h : a x ∈ univ.image a := mem_image.mpr ⟨x,mem_univ _,rfl⟩
    simp only [chooseLevels,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,level,mul_ite,
      mul_zero,mul_one,sum_ite_eq,h,↓reduceIte]
  rw [he,map_sum,Finset.mul_sum]
  exact sum_congr rfl fun r _ => by rw [map_smul,smul_eq_mul,polarity_gain]

theorem rounding (m : (Cell n → ℝ) →ₗ[ℝ] ℝ) (ha : ∀ x, |a x| ≤ 1) :
    |m a| ≤ 2 * m (chooseLevels m a) := by
  rw [chosen_value]
  have h := congrArg m (levels a)
  rw [map_sum] at h
  rw [←h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r hr => ?_)
  rw [map_smul,smul_eq_mul,abs_mul]
  obtain ⟨x,_,rfl⟩ := mem_image.mp hr
  exact mul_le_of_le_one_left (abs_nonneg _) (ha x)

#print axioms binary_chosen
#print axioms axial_chosen
#print axioms chosen_value
#print axioms rounding

end ADM.Split.MixTest
