import TorusQuadraticSchrodingerEquation

/-! # Continuity in the graph norm of particle number -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
open LatticeCharge (Site)
open AntiWick (Fock basis basis_left basis_right)
open AntiWick.Infinite (AllMode AllOcc Space)
open AntiWick.Infinite.Occupation (ParticleCap raised)
open ContinuousLinearMap (adjoint)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {s c t a k ε : ℝ} {x y : Space} {n m N : ℕ} {A : Finset Site} {i : Site}
open AntiWick.Infinite.Occupation (fock_mass)
open Essential (hamiltonian Weak stop stop_tendsto stop_cap)
namespace Schrodinger

theorem W_weighted (hx : regular x) (N : ℕ) : ‖W N x‖ ≤ ‖weighted x hx‖ := by
  refine le_of_sq_le_sq (hasSum_le (fun μ => ?_) (fock_mass _) (fock_mass _)) (norm_nonneg _)
  rw [W_apply_norm,weighted_apply]
  exact pow_le_pow_left₀ (mul_nonneg (weight_pos _ _).le (norm_nonneg _))
    (mul_le_mul_of_nonneg_right
      (add_le_add_right (Nat.cast_le.mpr (min_le_right _ _)) _) (norm_nonneg _)) _

theorem W_dist (hx : regular x) (hy : regular y) (N : ℕ) :
    ‖W N (x-y)‖ ≤ ‖weighted x hx - weighted y hy‖ := by
  refine le_of_sq_le_sq (hasSum_le (fun μ => ?_) (fock_mass _) (fock_mass _)) (norm_nonneg _)
  rw [W_apply_norm,lp.coeFn_sub,lp.coeFn_sub,Pi.sub_apply,Pi.sub_apply]
  change (weight N μ * ‖x μ-y μ‖)^2 ≤
    ‖Complex.ofReal ((μ.card:ℝ)+1) * x μ - Complex.ofReal ((μ.card:ℝ)+1) * y μ‖^2
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (mul_nonneg (weight_pos _ _).le (norm_nonneg _))
    (mul_le_mul_of_nonneg_right
      (add_le_add_right (Nat.cast_le.mpr (min_le_right _ _)) _) (norm_nonneg _)) _

theorem stop_weighted (hx : regular x) (n : ℕ) :
    stop n (weighted x hx) = stop n (W (2*n) x) := by
  apply lp.ext
  funext μ
  rw [Essential.stop_apply,Essential.stop_apply]
  split
  next h => rw [W_apply,weight_card h]; rfl
  rfl

theorem weighted_le (hx : regular x) {C : ℝ} (hb : ∀ N, ‖W N x‖ ≤ C) :
    ‖weighted x hx‖ ≤ C := by
  refine le_of_tendsto (stop_tendsto (weighted x hx)).norm (Eventually.of_forall fun n => ?_)
  rw [stop_weighted]
  exact (Essential.stop_le _ _).trans (hb _)

theorem growth (s c : ℝ) (A : Finset Site) {r t : ℝ} (hr : |r| ≤ a)
    (ht : |t| ≤ a) (hx : regular x) :
    ‖weighted _ (propagate_preserves_regular s c A r t hx)‖ ≤
      Real.exp (momentRate s c A a * |t-r|) * ‖weighted x hx‖ := by
  apply weighted_le
  exact W_bound_of_tendsto (cutoff_tendsto s c A r t x) (fun N =>
    (W_time s c A N hr ht x).trans (mul_le_mul_of_nonneg_left
      (W_weighted hx N) (Real.exp_pos _).le))

private theorem stop_dist (n : ℕ) (x y : Space) :
    dist (stop n x) (stop n y) ≤ dist x y := by
  have h : stop n x - stop n y = stop n (x-y) := by
    apply lp.ext
    funext μ
    rw [lp.coeFn_sub,Pi.sub_apply,Essential.stop_apply,Essential.stop_apply,
      Essential.stop_apply,lp.coeFn_sub,Pi.sub_apply]
    split <;> simp
  rw [dist_eq_norm,h,dist_eq_norm]
  exact Essential.stop_le _ _

private theorem stop_sq (n : ℕ) (x : Space) :
    dist x (stop n x)^2 = ‖x‖^2-‖stop n x‖^2 := by
  have h := Essential.stop_inner n x (stop n x)
  rw [Essential.stop_fix (stop_cap n x) le_rfl] at h
  rw [dist_eq_norm,norm_sub_sq (𝕜:=ℂ),← h,inner_self_eq_norm_sq]
  ring

/-- Local control of the total norm together with continuity of every
bounded number truncation rules out loss into high sectors. -/
theorem continuousAt_weighted {v : ℝ → Space} (hv : ∀ r, regular (v r))
    (hc : ContinuousAt v t) {b : ℝ → ℝ} (hb : ContinuousAt b t)
    (h₀ : b t = 1) (h : ∀ᶠ r in 𝓝 t, ‖weighted _ (hv r)‖ ≤ b r * ‖weighted _ (hv t)‖) :
    ContinuousAt (fun r => weighted _ (hv r)) t := by
  let Z := fun r => weighted _ (hv r)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hd : 0 < ε/3 := by positivity
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp (stop_tendsto (Z t)) _ hd).exists
  have hs : Continuous (stop n) :=
    continuous_iff_continuousAt.mpr fun y => Metric.continuousAt_iff.mpr fun δ hδ =>
      ⟨δ,hδ,fun {x} hx => (stop_dist _ x y).trans_lt hx⟩
  have hh : ContinuousAt (fun r => stop n (Z r)) t := by
    simp only [Z,stop_weighted]
    exact hs.continuousAt.comp ((W (2*n)).continuous.continuousAt.comp hc)
  have ha : ContinuousAt (fun r => (b r * ‖Z t‖)^2 - ‖stop n (Z r)‖^2) t :=
    ((hb.mul continuousAt_const).pow _).sub (hh.norm.pow _)
  have hl : (b t * ‖Z t‖)^2 - ‖stop n (Z t)‖^2 < (ε/3)^2 := by
    rw [h₀,one_mul,← stop_sq,dist_comm]
    exact pow_lt_pow_left₀ hn dist_nonneg (by norm_num)
  filter_upwards [h,ha.eventually (gt_mem_nhds hl),Metric.tendsto_nhds.mp hh.tendsto _ hd]
    with r hr hr' hr''
  have ht : dist (Z r) (stop n (Z r)) < ε/3 := by
    apply lt_of_pow_lt_pow_left₀ 2 hd.le
    rw [stop_sq]
    exact (sub_le_sub (pow_le_pow_left₀ (norm_nonneg _) hr 2) le_rfl).trans_lt hr'
  exact (dist_triangle (Z r) (stop n (Z r)) (Z t)).trans_lt
    ((add_lt_add ht ((dist_triangle _ (stop n (Z t)) _).trans_lt
      (add_lt_add hr'' hn))).trans_eq (by ring))

#print axioms W_dist
#print axioms growth
#print axioms continuousAt_weighted

end Schrodinger

end ADM.Quantum.Osgood.Quadratic
