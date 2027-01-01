import ClockFlow.PulseImage
import ClockFlow.TwoLifts

/-! A finite measurable cover for the distorted response on
the entire test interval. -/
noncomputable section
namespace ClockFlow.Golden.Waves
open Finset
variable {a x y u v h k t : ℝ} {N : ℕ} {i j m n : ℤ}

open MeasureTheory
def pairs (N : ℕ) := Finset.Icc (-(N:ℤ)) N ×ˢ Finset.Icc (-3:ℤ) 6
def spot (a : ℝ) (p : ℤ × ℤ) := site a p.1 (p.2-⌊p.1*a⌋)
def region (a : ℝ) (N : ℕ) (t : ℝ) (p : ℤ × ℤ) : Set ℝ :=
  Set.Icc (spot a p+cut N t p.1-2*t) (spot a p+cut N t p.1+2*t) ∪
  Set.Icc (spot a p-cut N t p.1-2*t) (spot a p-cut N t p.1+2*t)

theorem Scale.count (s : Scale N t) : ((pairs N).card:ℝ) ≤ 30*N := by
  rw [pairs,card_product,Int.card_Icc,Int.card_Icc]
  have j : ((N:ℤ)+1- -N).toNat = 2*N+1 := by omega
  rw [j,show ((6:ℤ)+1- -3).toNat = 10 by decide]
  norm_num
  linarith [s.large]

theorem measurable (a : ℝ) (N : ℕ) (t : ℝ) (p : ℤ × ℤ) :
    MeasurableSet (region a N t p) := measurableSet_Icc.union measurableSet_Icc

theorem Scale.width (s : Scale N t) (v : ℝ) :
    volume.real (Set.Icc (v-2*t) (v+2*t)) = 4*t := by
  rw [Real.volume_real_Icc,max_eq_left (by linarith [s.pos])]
  ring

theorem Scale.cover (s : Scale N t) (a : ℝ) (p : ℤ × ℤ) :
    volume.real (domain ∩ region a N t p) ≤ 8*t := by
  apply le_trans (measureReal_mono Set.inter_subset_right (s₂ := region a N t p)
    ((isCompact_Icc.union isCompact_Icc).measure_ne_top))
  unfold region
  apply (measureReal_union_le _ _).trans
  rw [s.width,s.width]
  linarith

theorem Scale.bucket (s : Scale N t) (w : x ∈ domain)
    (l : |i| ≤ (N:ℤ))
    (h : |x-(site a i m+cut N t i)| ≤ 2*t ∨ |x-(site a i m-cut N t i)| ≤ 2*t) :
    ∃ p ∈ pairs N, x ∈ region a N t p := by
  let p := (i,m+⌊i*a⌋)
  refine ⟨p,?_,?_⟩
  · have d : t ≤ N*t := by nlinarith [s.large,s.pos]
    have v := s.small i
    have k : 0 ≤ cut N t i := le_max_left _ _
    have u := Int.floor_le ((i:ℝ)*a)
    have z := Int.lt_floor_add_one ((i:ℝ)*a)
    obtain ⟨w1,w2⟩ := w
    have b : (-3:ℝ) ≤ m+(⌊i*a⌋:ℤ) ∧ (m:ℝ)+(⌊i*a⌋:ℤ) ≤ 6 := by
      unfold site at h
      rcases h with e|e <;> rw [abs_le] at e <;> constructor <;> linarith [s.radius]
    exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp l),mem_Icc.mpr (by exact_mod_cast b)⟩
  · have b : spot a p = site a i m := by simp [spot,p]
    unfold region
    rw [b]
    change x ∈ Set.Icc (site a i m+cut N t i-2*t) (site a i m+cut N t i+2*t) ∪
      Set.Icc (site a i m-cut N t i-2*t) (site a i m-cut N t i+2*t)
    rcases h with e|e
    · rw [abs_le] at e
      exact Or.inl ⟨by linarith,by linarith⟩
    · rw [abs_le] at e
      exact Or.inr ⟨by linarith,by linarith⟩

end ClockFlow.Golden.Waves
