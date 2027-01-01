import MellinPolynomial

/-! One polynomial sequence simultaneously approximates all finite
Euler derivatives of an arbitrary complex Mellin power. -/
noncomputable section
namespace ADM.Quantum.Response.Mellin

open Filter Set Metric
open scoped NNReal Topology Polynomial
set_option maxHeartbeats 500000


def mode (α : ℂ) (k : ℕ) (z : ℂ) := α^k * Complex.exp (α * Complex.log z)

theorem mode_deriv (α : ℂ) (k : ℕ) {z : ℂ} (hz : 0 < z.re) :
    HasDerivAt (mode α k) (α^k * (Complex.exp (α * Complex.log z) * (α * z⁻¹))) z :=
  (((Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl hz))).const_mul α).cexp).const_mul _

theorem euler_mode (α : ℂ) (k : ℕ) {z : ℂ} (hz : 0 < z.re) :
    euler (mode α k) z = mode α (k+1) z := by
  have hn : z ≠ 0 := by intro e; rw [e,Complex.zero_re] at hz; exact lt_irrefl _ hz
  rw [euler,(mode_deriv α k hz).deriv,mode,pow_succ]
  field_simp

theorem disks (α c : ℂ) {R : ℝ≥0} (hR : 0 < R) (hc : (R:ℝ) < c.re) :
    ∃ F : ℕ → ℕ →₀ ℂ, ∀ k : ℕ, OnDisks c R (fun n => jet (F n) k) (mode α k) := by
  have hp {z : ℂ} (hz : z ∈ closedBall c (R:ℝ)) : 0 < z.re := by
    rw [mem_closedBall,dist_comm,dist_eq_norm] at hz
    have e := Complex.re_le_norm (c-z)
    rw [Complex.sub_re] at e
    linarith
  have hd (k : ℕ) : DifferentiableOn ℂ (mode α k) (closedBall c R) :=
    fun _ hz => (mode_deriv α k (hp hz)).differentiableAt.differentiableWithinAt
  obtain ⟨F,hF⟩ := taylor_limit (hd 0) hR
  refine ⟨F,fun k => ?_⟩
  induction k with
  | zero => exact hF
  | succ k ih =>
    have ht := ih.euler_limit (fun n => jet_diff (F n) k)
      ((hd k).mono ball_subset_closedBall)
    intro r hr hrR
    have he := ht r hr hrR
    simp only [euler_jet] at he
    exact he.congr_right fun z hz => euler_mode α k
      (hp (ball_subset_closedBall (ball_subset_ball hrR.le hz)))

theorem approximate (α : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ F : ℕ → ℕ →₀ ℂ, ∀ k : ℕ,
      TendstoUniformlyOn
        (fun n (x : ℝ) => (F n).sum (fun j c => c * (j:ℂ)^k * (x:ℂ)^j))
        (fun x : ℝ => α^k * Complex.exp (α * (Real.log x:ℂ))) atTop (Set.Icc a b) := by
  let R : ℝ≥0 := ⟨b-a/2,by linarith⟩
  have hR : 0 < R := NNReal.coe_lt_coe.mp (show (0:ℝ) < b-a/2 by linarith)
  have hc : (R:ℝ) < (b:ℂ).re := by rw [Complex.ofReal_re]; change b-a/2 < b; linarith
  obtain ⟨F,hF⟩ := disks α b hR hc
  let r := b-3*a/4
  have hr : 0 < r := by unfold r; linarith
  have hrR : r < (R:ℝ) := by change b-3*a/4 < b-a/2; linarith
  have hs : Icc a b ⊆ Complex.ofReal ⁻¹' ball (b:ℂ) r := by
    intro x hx
    change dist (x:ℂ) (b:ℂ) < r
    rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr hx.2)]
    unfold r
    linarith [hx.1]
  refine ⟨F,fun k => ?_⟩
  have e := ((hF k r hr hrR).comp Complex.ofReal).mono hs
  apply e.congr_right
  intro x hx
  rw [Function.comp_apply,mode,← Complex.ofReal_log (ha.le.trans hx.1)]

#print axioms euler_mode
#print axioms disks
#print axioms approximate
end ADM.Quantum.Response.Mellin
