import GowdyCrossMomentBase

/-! # Inverse coordinates on the full slice

The first centered pair has two vanishing means. There is no condition
on the mean of the second pair. These constraints suffice to invert
the transformation for every value of the two real coordinates. -/

noncomputable section
namespace ADM.Gowdy.Cross.Moment
open Real Cauchy
open OrbitFourier (mean)
open ArealMean (center center_deriv center_means totalP totalP_eq)
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 3000

variable {ε L R T : ℝ} {d j : Data} {φ ψ γ : Field}

/-- First pair reconstructed from (m,P,h,p′,b,J). -/
def rebuild (q k : ℝ) (a b : Data) : Data where
  g x := a.g x + q
  p x := a.p x + (k + D b)/(2*π)
  g2 := a.g2.add contDiff_const
  p1 := a.p1.add contDiff_const

theorem rebuild_circle (q k : ℝ) {a b : Data} (ha : a.Circle) (hb : b.Circle) :
    (rebuild q k a b).Circle ∧ (rescale (-q) b).Circle :=
  ⟨⟨fun x => congrArg (· + q) (ha.1 x),fun x => congrArg (· + (k+D b)/(2*π)) (ha.2 x)⟩,
    rescale_circle _ hb⟩

theorem rebuild_split (d j : Data) :
    rebuild (m d) (P d j) (center d) (shape d j) = d ∧
      rescale (-m d) (shape d j) = j := by
  refine ⟨?_,rescale_cancel _ _⟩
  apply Data.ext
  · intro x
    exact sub_add_cancel _ _
  intro x
  change d.p x - mean d.p + (P d j + D (shape d j))/(2*π) = d.p x
  rw [P_add_D,totalP_eq,mul_div_cancel_left₀ _ two_pi_pos.ne',sub_add_cancel]

private theorem mean_shift {f : ℝ → ℝ} (hf : Continuous f) (r : ℝ) :
    mean (fun x => f x + r) = mean f + r := by
  rw [mean,mean,intervalIntegral.integral_add (hf.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,add_div,mul_div_cancel_left₀ _ two_pi_pos.ne']

theorem split_rebuild (q k : ℝ) (a b : Data) (ha : mean a.g = 0 ∧ mean a.p = 0) :
    m (rebuild q k a b) = q ∧
    P (rebuild q k a b) (rescale (-q) b) = k ∧
    center (rebuild q k a b) = a ∧
    shape (rebuild q k a b) (rescale (-q) b) = b := by
  have hm : mean (rebuild q k a b).g = q := by
    simp only [rebuild,mean_shift a.g2.continuous,ha.1,zero_add]
  have hp : mean (rebuild q k a b).p = (k + D b)/(2*π) := by
    simp only [rebuild,mean_shift a.p1.continuous,ha.2,zero_add]
  have hs : shape (rebuild q k a b) (rescale (-q) b) = b := by
    rw [shape,m,hm]
    simpa only [neg_neg] using rescale_cancel (-q) b
  refine ⟨hm,?_,?_,hs⟩
  · rw [P,hs,totalP_eq,hp,mul_div_cancel₀ _ two_pi_pos.ne',add_sub_cancel_right]
  apply Data.ext
  · intro x
    change a.g x + q - mean (rebuild q k a b).g = a.g x
    rw [hm,add_sub_cancel_right]
  intro x
  change a.p x + (k + D b)/(2*π) - mean (rebuild q k a b).p = a.p x
  rw [hp,add_sub_cancel_right]

theorem translation_rebuild (q k : ℝ) (a b : Data) (ha : mean a.g = 0 ∧ mean a.p = 0)
    (hc : a.Circle) (hb : b.Circle) :
    Canonical.translation (rebuild q k a b) (rescale (-q) b) = Canonical.translation a b := by
  obtain ⟨_,_,he,hf⟩ := split_rebuild q k a b ha
  rw [translation_split (rebuild_circle q k hc hb).1,he,hf]

#print axioms rebuild
#print axioms rebuild_circle
#print axioms rebuild_split
#print axioms split_rebuild
#print axioms translation_rebuild

end ADM.Gowdy.Cross.Moment
