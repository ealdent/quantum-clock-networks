import GowdyArealEnergyCoordinates

/-! # The two energy channels

The two signs encode disjoint momentum half-lines in copies of the
positive-energy subspace of the full Lebesgue space. Both maps are
contractions. Their normalization includes the full Jacobian.
-/
noncomputable section
namespace ADM.Gowdy.ArealEnergy
open History MeasureTheory Real Filter Set
open scoped InnerProductSpace Topology ENNReal
set_option maxHeartbeats 1000000
set_option maxRecDepth 2700

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {m : ℝ}

/-- Support on the positive energy half-line, modulo null sets. -/
def Positive (y : Kin E) : Prop := ∀ᵐ k ∂volume, k ≤ 0 → y k = 0

def encode (σ : Bool) (m : ℝ) : Kin E →L[ℂ] Kin E :=
  if hm : 0 < m then (toMomentum σ hm).pull else 0

def decode (σ : Bool) (m : ℝ) : Kin E →L[ℂ] Kin E :=
  if hm : 0 < m then (toEnergy σ hm).pull else 0

theorem encode_ae (σ : Bool) (hm : 0 < m) (x : Kin E) :
    ⇑(encode σ m x) =ᵐ[volume] fun k =>
      if 0 < k then (weight m k : ℂ) • x (sign σ * rad m k) else 0 := by
  rw [encode, dif_pos hm]
  refine ((toMomentum σ hm).pull_ae x).trans (Eventually.of_forall fun k => ?_)
  by_cases hk : 0 < k
  · have hr := rad_pos hm hk
    simp only [Branch.raw, toMomentum, indicator_of_mem (mem_Ioi.mpr hk),
      if_pos hk, abs_mul, abs_sign, one_mul, abs_of_pos (div_pos hm hr), weight]
  simp only [Branch.raw, toMomentum, indicator_of_notMem (mt mem_Ioi.mp hk), if_neg hk]

theorem decode_ae (σ : Bool) (hm : 0 < m) (y : Kin E) :
    ⇑(decode σ m y) =ᵐ[volume] (side σ).indicator
      (fun p => (backWeight m p : ℂ) • y (energy m p)) := by
  rw [decode, dif_pos hm]
  simpa only [Branch.raw, toEnergy, abs_div, abs_of_pos hm, backWeight] using
    (toEnergy σ hm).pull_ae y

theorem encode_positive (σ : Bool) (hm : 0 < m) (x : Kin E) :
    Positive (encode σ m x) := by
  filter_upwards [encode_ae σ hm x] with k hk
  intro h
  rw [hk, if_neg (not_lt.mpr h)]

theorem encode_bound (σ : Bool) (m : ℝ) (x : Kin E) : ‖encode σ m x‖ ≤ ‖x‖ := by
  unfold encode
  split
  · exact Branch.pull_bound _ x
  simp

theorem decode_bound (σ : Bool) (m : ℝ) (x : Kin E) : ‖decode σ m x‖ ≤ ‖x‖ := by
  unfold decode
  split
  · exact Branch.pull_bound _ x
  simp

theorem norm_encode_le (σ : Bool) (m : ℝ) : ‖encode (E := E) σ m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact encode_bound σ m x

theorem norm_decode_le (σ : Bool) (m : ℝ) : ‖decode (E := E) σ m‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
    rw [one_mul]; exact decode_bound σ m x

theorem encode_sq (σ : Bool) (hm : 0 < m) (x : Kin E) :
    ‖encode σ m x‖^2 = ∫ p in side σ, ‖x p‖^2 := by
  rw [encode, dif_pos hm]
  exact (toMomentum σ hm).pull_sq x

theorem decode_sq (σ : Bool) (hm : 0 < m) (y : Kin E) :
    ‖decode σ m y‖^2 = ∫ k in Ioi (0:ℝ), ‖y k‖^2 := by
  rw [decode, dif_pos hm]
  exact (toEnergy σ hm).pull_sq y

theorem norm_sq (hm : 0 < m) (x : Kin E) :
    ‖encode true m x‖^2 + ‖encode false m x‖^2 = ‖x‖^2 := by
  have ht : side true = Ioi 0 := by ext p; simp [side, sign]
  have hf : side false = Iio 0 := by ext p; simp [side, sign]
  have he := integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) (integrable_norm_sq x)
  rw [compl_Ioi, integral_Iic_eq_integral_Iio, integral_norm_sq] at he
  rw [encode_sq true hm, encode_sq false hm, ht, hf, he]

#print axioms Positive
#print axioms encode
#print axioms decode
#print axioms encode_ae
#print axioms decode_ae
#print axioms encode_positive
#print axioms encode_bound
#print axioms decode_bound
#print axioms norm_encode_le
#print axioms norm_decode_le
#print axioms encode_sq
#print axioms decode_sq
#print axioms norm_sq

end ADM.Gowdy.ArealEnergy
