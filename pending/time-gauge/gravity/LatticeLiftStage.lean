import LatticeLiftQuadratic

/-! # The first order truncation and exact nonlinear remainders

The index n counts corrections after the prescribed TT coefficient.
A truncation through t^(n+1) has actual residual divisible by t^(n+2). -/
noncomputable section
namespace ADM.Quantum.LatticeLift
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1900000
open LatticeCharge (Site Data charge)

structure Stage (h : Tensor R) (c : ℝ) (n : ℕ) (P : ℝ → Tensor R) (L : Tensor R) : Prop where
  sym : ∀ t, Sym (P t)
  reg : MatrixTaylor h P
  start : P 0 = 0
  poly : Fourier L
  mean : ∀ j, avg (flux h L j) = 0
  energy : ∃ F, Taylor h F ∧ ∀ᶠ t in 𝓝 (0:ℝ), residual h c t (P t) = t^(n+2) • F t
  momentum : ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, flux (g (path h t)).q (P t) j = t^(n+2) • flux h L j

theorem residual_start {h k : Tensor R} (hh : Transverse h) (hk : Transverse k) (c : ℝ) :
    ∃ F, Taylor h F ∧ ∀ᶠ t in 𝓝 (0:ℝ), residual h c t (t • k) = t^2 • F t := by
  obtain ⟨G,hg,he⟩ := scalar_quadratic hh
  let K := MatrixTaylor.fixed (h := h) hk.trig
  have hF := ((Taylor.inverse.mul ((path_metric hh).kinetic K K)).sub
    ((Taylor.fixed (hh.trig.pair hk.trig)).scale (c/2))).sub (Taylor.volume.mul hg)
  refine ⟨_,hF,?_⟩
  filter_upwards [he,path_q hh.sym] with t ht hs
  have hτ : pair (g (path h t)).q k = t • pair h k := by
    rw [hs,add_pair,hk.trace,zero_add,rate_pair]
  rw [residual,kin_scale_left,kin_scale_right,pair_rate,hτ,ht,smul_smul t t,smul_smul t t,
    ← sq,smul_sub,smul_sub,mul_smul_comm,mul_smul_comm,smul_comm (c/2)]

theorem momentum_start {h k : Tensor R} (hh : Transverse h) (hk : Transverse k) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, flux (g (path h t)).q (t • k) j = t^2 • flux h k j := by
  filter_upwards [path_q hh.sym] with t ht
  intro j
  rw [ht,flux_scale_right,flux_left,flux_flat hk.sym,hk.div,flux_scale_left]
  simp only [Pi.zero_apply,add_zero,neg_zero,zero_add,smul_smul,sq]

theorem start_stage (S : Finset Site) (x p : Data) (c : ℝ) (hz : ∀ j, charge S x p j = 0) :
    Stage (metricField S x) c 0 (fun t => t • metricField S p) (metricField S p) := by
  have hh := metric_tt S x
  have hk := metric_tt S p
  refine ⟨fun t => sym_scale hk.sym t,?_,zero_smul _ _,hk.trig,?_,
    residual_start hh hk c,momentum_start hh hk⟩
  · simpa only [pow_one] using
      (MatrixTaylor.fixed (h := metricField S x) hk.trig).param_mul 1
  · intro j
    rw [charge_mean,hz]

theorem momentum_step {h : Tensor R} {c : ℝ} {n : ℕ} {P : ℝ → Tensor R} {L : Tensor R}
    (hh : Transverse h) (hp : Stage h c n P L)
    {A : Tensor R} (ha : ∀ j, flux h L j + flux delta A j = 0) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ j, flux (g (path h t)).q (P t + t^(n+2) • A) j =
      t^(n+1+2) • flux h A j := by
  filter_upwards [hp.momentum,path_q hh.sym] with t he ht
  intro j
  rw [flux_right,he,flux_scale_right,ht,flux_left,flux_scale_left,← smul_add,← add_assoc,ha,
    zero_add,smul_smul,← pow_succ]

#print axioms start_stage
#print axioms momentum_step
end ADM.Quantum.LatticeLift
