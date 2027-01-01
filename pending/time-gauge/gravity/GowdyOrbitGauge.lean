import GowdyOrbitPackBase
import GowdyOrbitFourier
import GowdyArealLabel

/-! # Exact invariance of the projected and normalized orbit packets

A common spatial translation rotates all occupied modes simultaneously.
The Haar projection removes this translation before normalization.
-/
noncomputable section
namespace ADM.Gowdy.OrbitGauge
open Weyl Physical UV Operator OrbitPack
open Real
open ArealLabel (pCos pSin)
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2900
set_option maxRecDepth 3200

variable {S : Finset ℕ} {X Y X' Y' : ℕ → ℝ} {δ : ℝ}

/-- Only the modes in the chosen packet have to agree after rotation. -/
def Matches (S : Finset ℕ) (X Y X' Y' : ℕ → ℝ) (δ : ℝ) : Prop :=
  ∀ i ∈ S, X' i = cos (freq i * δ) * X i + sin (freq i * δ) * Y i ∧
    Y' i = -sin (freq i * δ) * X i + cos (freq i * δ) * Y i

theorem data_turn (h : Matches S X Y X' Y' δ) (r : ℝ) :
    Operator.turn (angles δ) (data S X Y r) = data S X' Y' r := by
  apply Subtype.ext
  funext i
  by_cases hi : i ∈ S
  · simp only [Operator.turn,data,if_pos hi,angles,OrbitPack.label,Label.rot,(h i hi).1,(h i hi).2]
    congr 1 <;> ring
  simp only [Operator.turn,data,if_neg hi,rot_origin]

theorem input_shift (h : Matches S X Y X' Y' δ) (r : ℝ) :
    shift δ (input S X Y r) = input S X' Y' r := by
  rw [input,input,shift,rotate_gen,data_turn h]

theorem avg_shift (δ : ℝ) (w : Sector) : avgMap (shift δ w) = avgMap w := by
  apply Subtype.ext
  change (∫ x in (0:ℝ)..2*π, shift x (shift δ w)) = ∫ x in (0:ℝ)..2*π, shift x w
  simp only [←shift_add,add_comm _ δ]
  exact shifted_integral (shift_continuous w)
    (fun x => congrArg (fun U => U w) (shift_periodic x)) δ

theorem projection_eq (h : Matches S X Y X' Y' δ) (r : ℝ) :
    projection S X Y r = projection S X' Y' r := by
  rw [projection,projection,←input_shift h,avg_shift]

theorem weight_eq (h : Matches S X Y X' Y' δ) (r : ℝ) :
    weight S X Y r = weight S X' Y' r :=
  congrArg norm (projection_eq h r)

theorem prepared_eq (h : Matches S X Y X' Y' δ) (r : ℝ) :
    prepared S X Y r = prepared S X' Y' r := by
  rw [prepared,prepared,weight_eq h,projection_eq h]

variable {u v : ℝ → ℝ} {c : ℝ}

theorem matches_shift (hu : Continuous u) (pu : Function.Periodic u (2*π))
    (h : ∀ x, v x = u (x+δ) + c) (S : Finset ℕ) (s : ℝ) :
    Matches S (pCos s u) (pSin s u) (pCos s v) (pSin s v) δ := by
  rw [show v = (fun x => u (x+δ)+c) from funext h]
  intro i _
  have ht := OrbitFourier.coordinates_shift hu pu δ c i
  simp only [pCos,pSin,ht.1,ht.2,add_div,mul_div_assoc,and_self]

/-- Translation and addition of a constant preserve the exact finite packet
for every amplitude and every positive areal scale. The proof also works
for the totalized real arithmetic at other values of the scale. -/
theorem prepared_invariant (hu : Continuous u) (pu : Function.Periodic u (2*π))
    (h : ∀ x, v x = u (x+δ) + c) (S : Finset ℕ) (r s : ℝ) :
    prepared S (pCos s u) (pSin s u) r = prepared S (pCos s v) (pSin s v) r :=
  prepared_eq (matches_shift hu pu h S s) r

#print axioms Matches
#print axioms data_turn
#print axioms input_shift
#print axioms avg_shift
#print axioms projection_eq
#print axioms weight_eq
#print axioms prepared_eq
#print axioms matches_shift
#print axioms prepared_invariant

end ADM.Gowdy.OrbitGauge
