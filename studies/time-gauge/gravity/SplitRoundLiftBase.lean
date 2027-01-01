import SplitAxialLift

/-! # Smooth periodic interpolation of binary profiles with fixed amplitude -/
noncomputable section
namespace ADM.Split.RoundLift
open SplitLimit TorusSpace SplitADM Repeat
open AxialData (Longitudinal)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3200

variable {n : ℕ} {a : Cell n → ℝ}

def squash (f : R) : R :=
  ⟨fun x => Real.sin (Real.pi * eval x f) / 2,
    ((contDiff_const.mul (TorusSpace.smooth f)).sin.div_const 2), fun i x =>
      congrArg (fun r => Real.sin (Real.pi * r) / 2) (TorusSpace.periodic f i x)⟩

theorem eval_squash (f : R) (x : Point) :
    eval x (squash f) = Real.sin (Real.pi * eval x f) / 2 := rfl

theorem squash_bound (f : R) (x : Point) : |eval x (squash f)| ≤ (1:ℝ)/2 := by
  rw [eval_squash, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by norm_num)

theorem squash_longitudinal {f : R} (hf : Longitudinal f) : Longitudinal (squash f) := by
  intro x y h
  rw [eval_squash, eval_squash, hf x y h]

theorem sample_squash {f : R} (hf : sample n f = a)
    (hb : ∀ x, |a x| = (1:ℝ)/2) : sample n (squash f) = a := by
  funext x
  change Real.sin (Real.pi * sample n f x) / 2 = a x
  rw [hf]
  rcases (abs_eq (by norm_num : 0 ≤ (1:ℝ)/2)).mp (hb x) with h | h
  · rw [h, mul_one_div, Real.sin_pi_div_two]
  rw [h, mul_neg, mul_one_div, Real.sin_neg, Real.sin_pi_div_two, neg_div]

/-- The same amplitude bound holds between nodes and is independent of the grid. -/
theorem lift (ha : Dispersion.Axial a) (hb : ∀ x, |a x| = (1:ℝ)/2) :
    ∃ u : R, Longitudinal u ∧ sample n u = a ∧ ∀ x : Point, |eval x u| ≤ (1:ℝ)/2 :=
  ⟨squash (AxialData.extend a), squash_longitudinal (AxialData.cylinder_longitudinal _),
    sample_squash (AxialData.sample_extend ha) hb, squash_bound _⟩

/-- No axial hypothesis is needed for a smooth interpolation of a binary mask. -/
theorem zero_one (hb : ∀ x, a x = 0 ∨ a x = 1) :
    ∃ u : R, sample n u = a ∧ ∀ x : Point, 0 ≤ eval x u ∧ eval x u ≤ 1 := by
  let b := fun x => a x - 1/2
  have h : ∀ x, |b x| = (1:ℝ)/2 := by
    intro x
    rcases hb x with hx | hx <;> norm_num [b,hx]
  let f := NodeJet.scalar b 0
  have hs : sample n (squash f) = b :=
    sample_squash (funext (NodeJet.scalar_value b 0)) h
  have he (x : Point) : eval x (half R) = (1:ℝ)/2 := rfl
  refine ⟨squash f + half R, ?_, ?_⟩
  · funext x
    rw [sample, map_add, he]
    change sample n (squash f) x + 1/2 = a x
    rw [hs, show b x = a x - 1/2 from rfl, sub_add_cancel]
  intro x
  rw [map_add, he]
  obtain ⟨hl,hu⟩ := abs_le.mp (squash_bound f x)
  constructor <;> linarith

#print axioms squash
#print axioms eval_squash
#print axioms squash_bound
#print axioms squash_longitudinal
#print axioms sample_squash
#print axioms lift
#print axioms zero_one
end ADM.Split.RoundLift
