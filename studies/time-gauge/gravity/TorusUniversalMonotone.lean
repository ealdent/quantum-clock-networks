import TorusUniversalWindow

/-! # Energy averaged over opposite shear momenta increases with the magnitude -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Universal
open TorusSpace Wheeler Filter Set
open AntiWick.Infinite (AllMode law)
open scoped InnerProductSpace
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

theorem positive_average {F G K : ℝ → ℝ} (ha : 0 < a)
    (hF : ∀ t, |t| ≤ a → HasDerivAt F (G t) t)
    (hG : ∀ t, |t| ≤ a → HasDerivAt G (K t) t)
    (hK : ∀ t, |t| ≤ a → 0 < K t) :
    StrictMonoOn (fun t => F t + F (-t)) (Icc 0 a) := by
  have hg : StrictMonoOn G (Icc (-a) a) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
    · exact fun t ht => (hG t (abs_le.mpr ht)).continuousAt.continuousWithinAt
    · intro t ht
      have hmem : t ∈ Icc (-a) a := interior_subset ht
      have he : |t| ≤ a := abs_le.mpr hmem
      rw [(hG t he).deriv]
      exact hK t he
  have hsum (t : ℝ) (ht : t ∈ Icc 0 a) :
      HasDerivAt (fun x => F x + F (-x)) (G t - G (-t)) t := by
    have ht' : |t| ≤ a := (abs_of_nonneg ht.1).le.trans ht.2
    have hm := (hF (-t) (by rwa [abs_neg])).comp t (hasDerivAt_id' t).neg
    simpa only [Function.comp_def,mul_neg,mul_one,sub_eq_add_neg] using (hF t ht').add hm
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · exact fun t ht => (hsum t ht).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    rw [(hsum t (Ioo_subset_Icc_self ht)).deriv]
    exact sub_pos.mpr (hg ⟨neg_le_neg ht.2.le, by linarith [ht.1]⟩
      ⟨by linarith [ht.1],ht.2.le⟩ (by linarith [ht.1]))

def two (u : Atlas s c) (g : Fin 5) (d : State) (t : ℝ) :=
  u.H (atP d g t) + u.H (atP d g (-t))

theorem rising (ha : Window u a) (hc : Curved u a) (g : Fin 5) (hd : d ∈ domain s a) :
    StrictMonoOn (two u g d) (Icc 0 a) := by
  have hm (t : ℝ) (ht : |t| ≤ a) : atP d g 0 + t • direction g ∈ domain s a := by
    rw [← atP_eq]
    exact atP_mem hd g ht
  apply positive_average (G := fun t => fderiv ℝ u.H (atP d g 0 + t • direction g) (direction g))
    (K := fun t => curvature u g (atP d g 0 + t • direction g))
    (F := fun t => u.H (atP d g t)) ha.pos
  · intro t ht
    have e : (fun r => u.H (atP d g r)) =
        (fun r => u.H (atP d g 0 + r • direction g)) := funext fun r => congrArg u.H (atP_eq d g r)
    rw [e]
    exact line_deriv _ _ _ (u.analytic_H (ha.inside _ (hm t ht))).differentiableAt
  · exact fun t ht => force_deriv _ _ _ _ (ha.inside _ (hm t ht))
  · exact fun t ht => hc _ (hm t ht) _

#print axioms rising

end ADM.Quantum.TorusAtlas.Clip.Universal
