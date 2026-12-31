import SliceWeylRecoilMass

/-! # A uniform exterior witness for the planar recoil multiplier -/
noncomputable section
namespace ADM.Slice.Tidal.Recoil
open Filter MeasureTheory Set WaveSharp AddCircle
open scoped Real Topology ComplexConjugate
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000
variable {δ : ℝ}

def height : ℝ := excess 0 / 2

theorem height_pos : 0 < height := half_pos (excess_pos 0)
theorem height_eq : height = (Real.sqrt 2 - 1) / 2 := by rw [height,excess_zero]

theorem signed_exterior (p : Smear.Profile δ) (hp : ∀ n, p.a n ≤ 1) :
    ∃ x : ℝ, distance < |Real.sin (x/2)| ∧
      height < ∑' n : ℤ, excess n * p.a n * Real.cos (n*x) := by
  obtain ⟨x,hx,hh⟩ := positive_exterior p hp
  refine ⟨x,hx,?_⟩
  rw [(excess_sum p x).tsum_eq,height]
  linarith only [mul_lt_mul_of_pos_left hh (excess_pos 0)]

theorem signed_full_exterior (p : Smear.Profile δ) (hd : δ < distance)
    (hp : ∀ n, p.a n ≤ 1) :
    ∃ x : ℝ, distance < |Real.sin (x/2)| ∧
      height < ∑' n : ℤ,
        (|(n:ℝ)| + 2) / Real.sqrt ((n:ℝ)^2 + 2) * p.a n * Real.cos (n*x) := by
  obtain ⟨x,hx,hh⟩ := signed_exterior p hp
  refine ⟨x,hx,?_⟩
  rw [(full_sum p (hd.trans hx)).tsum_eq,← (excess_sum p x).tsum_eq]
  exact hh

theorem exterior :
    ∃ c : ℝ, 0 < c ∧ ∃ b : ℝ, 0 < b ∧
    ∀ {δ : ℝ} (p : Smear.Profile δ), (∀ n, p.a n ≤ 1) →
    ∃ x : ℝ, c < |Real.sin (x/2)| ∧ b < |∑' n : ℤ, excess n * p.a n * Real.cos (n*x)| := by
  refine ⟨distance,distance_pos,height,height_pos,?_⟩
  intro δ p hp
  obtain ⟨x,hx,hh⟩ := signed_exterior p hp
  exact ⟨x,hx,hh.trans_le (le_abs_self _)⟩

theorem full_exterior :
    ∃ c : ℝ, 0 < c ∧ ∃ b : ℝ, 0 < b ∧
    ∀ {δ : ℝ} (p : Smear.Profile δ), δ < c → (∀ n, p.a n ≤ 1) →
    ∃ x : ℝ, c < |Real.sin (x/2)| ∧ b < |∑' n : ℤ,
      (|(n:ℝ)| + 2) / Real.sqrt ((n:ℝ)^2 + 2) * p.a n * Real.cos (n*x)| := by
  refine ⟨distance,distance_pos,height,height_pos,?_⟩
  intro δ p hd hp
  obtain ⟨x,hx,hh⟩ := signed_full_exterior p hd hp
  exact ⟨x,hx,hh.trans_le (le_abs_self _)⟩

/-- In particular, the convolution of two explicit equal probes has the same
strict signed lower bound at a distance independent of both their widths. -/
theorem full_combined (hd : 0 < δ) (hu : δ ≤ 1) (hδ : δ + δ < distance) :
    ∃ x : ℝ, distance < |Real.sin (x/2)| ∧
      height < ∑' n : ℤ,
        (|(n:ℝ)| + 2) / Real.sqrt ((n:ℝ)^2 + 2) *
          ((Smear.profile hd hu).a n)^2 * Real.cos (n*x) := by
  let p := Smear.profile hd hu
  have hp : ∀ n, (p.combine p).a n ≤ 1 := by
    intro n
    rw [Smear.Profile.combine_a]
    exact (mul_le_of_le_one_right (p.nonneg n) (profile_le hd hu n)).trans (profile_le hd hu n)
  simpa only [Smear.Profile.combine_a,p,← sq] using signed_full_exterior (p.combine p) hδ hp

#print axioms signed_full_exterior
#print axioms exterior
#print axioms full_exterior
#print axioms full_combined

end ADM.Slice.Tidal.Recoil
