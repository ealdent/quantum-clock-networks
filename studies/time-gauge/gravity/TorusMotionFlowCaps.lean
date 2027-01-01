import TorusMotionFlowTransport

/-! # Uniform clock bounds and the effect of a saturated shear coordinate -/
noncomputable section
namespace ADM.Quantum.Motion
open Filter Set
open scoped Topology ContDiff
open LatticeCharge (Site idx)
open TorusAtlas (Atlas Coord weaken shearUnit wave)
open TorusAtlas.Clip (Window Slots slots domain domain_iff compact compactSet mem_compactSet)
open TorusAtlas.Homogeneous (Trajectory)
open Osgood
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a T ε D B L C t E : ℝ} {u : Atlas s c} {w : Window u a}
  {d d₀ z v : TorusAtlas.State} {γ : ℝ → TorusAtlas.State}

open TorusAtlas.Clip (single bound)

private theorem compact_lip {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : Set X} (hK : IsCompact K)
    (hc : Convex ℝ K) {f : X → Y} (hs : ∀ x ∈ K, ContDiffAt ℝ 2 f x) :
    ∃ L ≥ 0, ∀ d ∈ K, ∀ z ∈ K, ‖f d - f z‖ ≤ L * ‖d-z‖ := by
  have hr : ContinuousOn (fderiv ℝ f) K :=
    fun y hy => ((hs y hy).fderiv_right (m:=1) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨L,hL⟩ := hK.exists_bound_of_continuousOn hr
  refine ⟨|L|,abs_nonneg _,fun d hd z hz => ?_⟩
  exact hc.norm_image_sub_le_of_norm_fderiv_le
    (fun y hy => (hs y hy).differentiableAt (by norm_num))
    (fun y hy => (hL y hy).trans (le_abs_self _)) hz hd

theorem jet_lipschitz (w : Window u a) :
    ∃ L ≥ 0, ∀ d ∈ compactSet s a, ∀ z ∈ compactSet s a,
      ‖clockJet u d - clockJet u z‖ ≤ L * ‖d-z‖ := by
  have hc : Convex ℝ (compactSet s a) :=
    ((convex_closedBall ((s,0,0):TorusAtlas.State) a).linear_image weaken.toLinearMap).closure
  have hs (y) (hy : y ∈ compactSet s a) : ContDiffAt ℝ 2 (clockJet u) y :=
    clockJet_smooth (w.inside _ (TorusAtlas.Clip.compact_subset s a hy))
  exact compact_lip (compact s a) hc hs

theorem gap_cap (hd : d ∈ domain s a) (hz : z ∈ domain s a) (j : Fin 5) :
    |qGap d z j| ≤ 2*a ∧ |pGap d z j| ≤ 2*a := by
  have hb {x y : TorusModuli.Hom} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ a) :
      |x j-y j| ≤ 2*a := by
    rw [two_mul]
    exact (abs_sub _ _).trans (add_le_add
      ((norm_le_pi_norm x j).trans hx) ((norm_le_pi_norm y j).trans hy))
  exact ⟨hb (domain_iff.mp hd).2.1.1 (domain_iff.mp hz).2.1.1,
    hb (domain_iff.mp hd).2.2.1 (domain_iff.mp hz).2.2.1⟩

/-- Constants collected from compactness, the fixed clip and the classical
input. None depend on the quantum widths, the raw label or a mode cutoff. -/
structure FlowCaps (u : Atlas s c) (a D : ℝ) where
  C : ℝ
  B : ℝ
  L : ℝ
  J : ℝ
  Cpos : 0 ≤ C
  Bpos : 0 ≤ B
  Lpos : 0 ≤ L
  Jpos : 0 ≤ J
  slope : ∀ d ∈ domain s a, ∀ E : ℝ, excess u d ≤ E → E ≤ D / exp 1 →
    ∀ v : TorusAtlas.State, low v = v → ‖v‖ ≤ 1 →
      |fderiv ℝ (excess u) d v| ≤ C * Osgood.phi D E
  clock : ∀ d ∈ domain s a, ‖clockJet u d‖ ≤ B
  lip : ∀ d ∈ compactSet s a, ∀ z ∈ compactSet s a,
    ‖clockJet u d - clockJet u z‖ ≤ L * ‖d-z‖
  clip : ∀ x : ℝ, ‖deriv (single a) x‖ ≤ J

theorem flow_caps (w : Window u a) (b : WaveBounds u a) (hD : 1 ≤ D) :
    Nonempty (FlowCaps u a D) := by
  obtain ⟨C,hC,hc⟩ := b.slope D hD
  obtain ⟨B,hB,hb⟩ := clockJet_cap w
  obtain ⟨L,hL,hl⟩ := jet_lipschitz w
  obtain ⟨J,hJ,_,hj⟩ := clip_derivative_cap w.pos
  exact ⟨⟨C,B,L,J,hC,hB,hL,hJ.le,hc,hb,hl,hj⟩⟩

namespace FlowCaps
variable (m : FlowCaps u a D)

def jacConst := (m.J^2+1)*(16/a)

theorem jac_abs (x p : Slots) (j : Fin 5) : |shearJac a x p j| ≤ m.J^2 := by
  rw [shearJac,abs_mul,sq]
  exact mul_le_mul (m.clip _) (m.clip _) (abs_nonneg _) m.Jpos

/-- Below the shear margin the derivative of the clip is exactly one.
Above it the uniform derivative cap costs one power of the distance. -/
theorem jac_close (w : Window u a) {x p : Slots} (hz : ‖z.2‖ ≤ a/4)
    (j : Fin 5) (hx : |single a (x.1 j) - z.2.1.1 j| ≤ sqrt E)
    (hp : |single a (p.1 j) - z.2.2.1 j| ≤ sqrt E) :
    |shearJac a x p j - 1| ≤ m.jacConst * sqrt E := by
  have ha := w.pos
  by_cases h : sqrt E < a/16
  · have hid (y : Slots) (v : Coord) (hv : ‖v‖ ≤ a/4)
        (he : |single a (y.1 j) - v.1 j| ≤ sqrt E) :
        deriv (single a) (y.1 j) = 1 := by
      have hs := clipped_small ha (hom_center hv j) (he.trans_lt h)
      rw [single_recover ha hs] at hs
      exact clipped_scalar_deriv ha (by linarith only [hs,sq_nonneg a])
    rw [shearJac,hid x _ ((norm_fst_le _).trans hz) hx,hid p _ ((norm_snd_le _).trans hz) hp,
      mul_one,sub_self,abs_zero]
    unfold jacConst
    positivity
  have hh : 1 ≤ 16/a * sqrt E := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith only [le_of_not_gt h]
  rw [jacConst,mul_assoc]
  exact (abs_sub _ _).trans ((add_le_add (m.jac_abs x p j) (abs_one.le)).trans
    (le_mul_of_one_le_right (by positivity) hh))

theorem clock_abs (hd : d ∈ domain s a) (hv : ‖v‖ ≤ 1) : |clockJet u d v| ≤ m.B :=
  ((clockJet u d).le_of_opNorm_le (m.clock d hd) v).trans (mul_le_of_le_one_right m.Bpos hv)

#print axioms jac_close
end FlowCaps
#print axioms flow_caps

end ADM.Quantum.Motion
