import LatticeReducedTriad
import EinsteinRotated

/-! # Nonzero cubic scale response on full nonlinear vacuum data -/
noncomputable section
namespace ADM.Quantum.LatticeReduced
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeExact
open LatticeCharge (Site Data charge synth)
open HJ.Flow.DeSitter.Torus (Triad siteK)
open HJ.TensorCubic (V)
open HJ.TensorCubic.Rotate (samples_bound radius_pos)

/-- Each fixed lattice triangle admits a finite experiment. The small
amplitude interval need not be uniform in the frequencies. -/
theorem exact_samples (s : ℝ) {c : ℝ} (hc : c ≠ 0) (n j : ℕ) (hn : 1 ≤ n) :
    let r := Real.sqrt ((n:ℝ)^2 + (j:ℝ)^2)
    let a := Real.pi/2
    ∃ (g : Triad) (u : Probes s c g.support),
      siteK g.a = 3*r ∧ siteK g.b = 4*r ∧ siteK g.d = 5*r ∧ V g ≠ 0 ∧
      Tendsto (scan g u a a a) (𝓝[≠] 0) (𝓝 (-(Real.exp s * V g))) ∧
      ∀ᶠ t in 𝓝[≠] (0:ℝ),
        (Real.exp s * (697/100*r^2))^2 < 16 * (scan g u a a a t)^2 ∧
        ∀ w ∈ settings g.support (setting g.a a) (setting g.b a) (setting g.d a),
          Vacuum c (pencil s (metricField g.support w) t) ((u w).W t) := by
  obtain ⟨g,_,_,_,ha,hb,hd,h⟩ := samples_bound n j hn
  obtain ⟨u⟩ := probes_exist s hc g.support
  let r := Real.sqrt ((n:ℝ)^2 + (j:ℝ)^2)
  have hr : 0 < r := radius_pos n j hn
  have hp : 0 < (697/100*r^2)^2 := by positivity
  have hv : V g ≠ 0 := by
    intro e
    rw [e,zero_pow (by decide : 2 ≠ 0),mul_zero] at h
    exact hp.not_ge h
  have hbnd : (Real.exp s * (697/100*r^2))^2 < 16 * (-(Real.exp s * V g))^2 := by
    rw [neg_sq,mul_pow,mul_pow (Real.exp s),mul_left_comm (16:ℝ)]
    apply mul_lt_mul_of_pos_left _ (sq_pos_of_pos (Real.exp_pos _))
    exact lt_of_le_of_lt h (mul_lt_mul_of_pos_right (by norm_num) (sq_pos_of_ne_zero hv))
  refine ⟨g,u,ha,hb,hd,hv,cosine_limit g u,?_⟩
  exact ((((cosine_limit g u).pow 2).const_mul 16).eventually (lt_mem_nhds hbnd)).and
    ((list_vacuum u _).filter_mono nhdsWithin_le_nhds)

/-- Any nonzero active coordinate gives a definite sign for the scale
momentum, even though the underlying DeWitt supermetric is indefinite. -/
def Excited (S : Finset Site) (x p : Data) : Prop :=
  ∃ i ∈ S, ∃ j : Fin 2, x (LatticeCharge.idx i j) ≠ 0 ∨ p (LatticeCharge.idx i j) ≠ 0

theorem quadratic_positive {S : Finset Site} {x p : Data} (s : ℝ) (hx : Excited S x p) :
    0 < quadratic s (metricField S x) (metricField S p) := by
  rw [quadratic_eq,coordinates,potential,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  simp only [← sq]
  apply Finset.sum_pos'
  · intro i _
    have e := LatticeTT.freqSq_pos (TensorForm.forward_ne i.1.property)
    positivity
  · obtain ⟨i,hi,j,hj⟩ := hx
    refine ⟨i,hi,?_⟩
    have e := LatticeTT.freqSq_pos (TensorForm.forward_ne i.1.property)
    rcases (show j = 0 ∨ j = 1 by omega) with h|h <;> subst j <;>
      rcases hj with a|a <;> have ha := sq_pos_of_ne_zero a <;> positivity

theorem Solution.nonzero {S : Finset Site} {x p : Data} {s c : ℝ}
    (u : Solution s c S x p) (hx : Excited S x p) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), 0 < u.H t ∧ 0 < c * u.scaleMomentum t ∧
      Vacuum c (pencil s (metricField S x) t) (u.W t) := by
  filter_upwards [u.quadratic_limit.eventually (lt_mem_nhds (quadratic_positive s hx)),
    mem_nhdsWithin_of_mem_nhds u.vacuum] with t ht hv
  have h := ((div_pos_iff.mp ht).resolve_right fun e => (sq_nonneg t).not_gt e.2).1
  refine ⟨h,?_,hv⟩
  rw [Solution.H,HJ.Flow.hubble] at h
  linarith

#print axioms quadratic_positive
#print axioms Solution.nonzero
#print axioms exact_samples
end ADM.Quantum.LatticeReduced
