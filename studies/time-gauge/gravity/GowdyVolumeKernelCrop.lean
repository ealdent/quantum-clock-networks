import GowdyVolumeGram
import GowdyVolumeLimit

/-! # Removing the finite-carrier cutoff locally -/
noncomputable section
namespace ADM.Gowdy.VolumeKernel
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory VolumeProp VolumeGraph VolumeSharp VolumeGram
open scoped InnerProductSpace ComplexConjugate
variable {D h a b s p q : ℝ}

abbrev Domain := ℝ × ℝ × ℝ
abbrev Kernel := ℝ → ℝ → ℝ → ℂ

def flat (g : Kernel) (x : Domain) := g x.1 x.2.1 x.2.2

def crop (s : ℝ) (x : Domain) : Domain :=
  (x.1, max (-(s/2)) x.2.1, max (-(s/2)) x.2.2)

theorem crop_gap (d p q : ℝ) : |max d p - max d q| ≤ |p-q| := by
  rcases le_total d p with h₁|h₁ <;> rcases le_total d q with h₂|h₂
  · rw [max_eq_right h₁,max_eq_right h₂]
  · rw [max_eq_right h₁,max_eq_left h₂,abs_of_nonneg (sub_nonneg.mpr h₁),
      abs_of_nonneg (sub_nonneg.mpr (h₂.trans h₁))]
    linarith
  · rw [max_eq_left h₁,max_eq_right h₂,abs_of_nonpos (sub_nonpos.mpr h₂),
      abs_of_nonpos (sub_nonpos.mpr (h₁.trans h₂))]
    linarith
  · rw [max_eq_left h₁,max_eq_left h₂,sub_self,abs_zero]
    exact abs_nonneg _

theorem crop_variation (hD : 0 ≤ D) (s : ℝ) (x y : Domain) :
    variation D (crop s x) (crop s y) ≤ variation D x y := by
  have hL := ceiling_pos hD (|x.1|+|y.1|)
  simp only [variation,crop]
  gcongr _ * ?_ * _ + (Real.sqrt (_ * ?_ * _) + Real.sqrt (_ * ?_ * _))
  all_goals exact crop_gap _ _ _

theorem crop_right {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) (x : Domain) :
    ∃ U ∈ 𝓝 x, ∀ᶠ n in atTop, ∀ y ∈ U, crop (r n) y = y := by
  let l := min x.2.1 x.2.2 - 1
  refine ⟨{y : Domain | l < y.2.1 ∧ l < y.2.2},?_,?_⟩
  · have h₁ : l < x.2.1 := (sub_lt_self _ one_pos).trans_le (min_le_left _ _)
    have h₂ : l < x.2.2 := (sub_lt_self _ one_pos).trans_le (min_le_right _ _)
    exact inter_mem ((continuous_fst.comp continuous_snd).continuousAt.eventually
      (lt_mem_nhds h₁)) ((continuous_snd.comp continuous_snd).continuousAt.eventually
        (lt_mem_nhds h₂))
  · filter_upwards [hr.eventually (eventually_ge_atTop (-2*l))] with n hn y hy
    have hh : -(r n/2) ≤ l := by linarith
    change l < y.2.1 ∧ l < y.2.2 at hy
    simp [crop,max_eq_right (hh.trans hy.1.le),max_eq_right (hh.trans hy.2.le)]

#print axioms flat
#print axioms crop
#print axioms crop_gap
#print axioms crop_variation
#print axioms crop_right

end ADM.Gowdy.VolumeKernel
