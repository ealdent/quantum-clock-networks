import TorusComplementStability

/-! # A derivative-free pointwise branch condition for the actual charts -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Complementary
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (Lattice TT freqSq freq tensor pol)
open LatticeAtlas (atomTT atom_pack atom_free SmoothLimit)
open Contact (partials)

open Project (Rapid readout readout_rapid total total_free synth_wave)
open TensorForm (K K_pos K_ge_one Ray Forward forward_ne shift)
open LatticeGauge (parts strain strain_entry)
open TorusLapse (flatGauge metricRate Cap)
open TorusMetric (drift bend)
variable {s c : ℝ} {d : State} {u : Atlas s c}

variable {x : Point} {P P' h : Tensor R} {m n a : ℝ} {z : Q}

theorem cap_smul (hp : Cap x P m) (b : ℝ) : Cap x (b • P) (|b| * m) := by
  intro i j
  rw [Pi.smul_apply,Pi.smul_apply,map_smul,smul_eq_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hp i j) (abs_nonneg _)

theorem cap_mid (hp : Cap x P m) (hp' : Cap x P' m) : Cap x (mid P P') m := by
  refine (cap_smul (hp.plus hp') (1/2)).le ?_
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  linarith

theorem cap_normal {q : Tensor R} (hq : Cap x q n) (hp : Cap x P m) :
    Cap x (TorusMetric.normal q P) (27*n^2*m) := by
  rw [TorusMetric.normal,both_act]
  have h₁ := cap_smul (hq.contract (hp.contract hq.transpose)) 2
  have h₂ := hq.by_scalar (hq.test hp)
  refine (h₁.minus h₂).le ?_
  rw [abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_of_eq (by ring)

theorem bend_real (z : Q) (P : Tensor R) (a : ℝ) :
    a • bend z P = bend z (a • P) := by
  simp only [bend,TorusMetric.normal,both_real,pair_rate,smul_sub]
  funext i j
  apply eval_ext
  intro x
  simp only [Pi.smul_apply,Pi.sub_apply,smul_eq_mul,map_smul,map_mul,map_sub]
  ring

theorem cap_rate (hq : (g z).q = delta+h) (hh : Cap x h (1/1000))
    (hw : |eval x (g z).w| ≤ 2)
    (hp : Cap x (a • P) (1/40000)) (hp' : Cap x (a • P') (1/40000)) :
    Cap x (errorRate z h a (mid P P')) (1/400) := by
  have hq' : Cap x (g z).q (1+1/1000) := by rw [hq]; exact (Cap.delta x).plus hh
  have hm : Cap x (a • mid P P') (1/40000) := by
    rw [mid,smul_comm a,smul_add]
    exact cap_mid hp hp'
  rw [errorRate,bend_real,bend]
  exact (hh.minus ((cap_normal hq' hm).by_scalar hw)).le (by norm_num)

/-- Uniqueness is local to the expanding or contracting branch. The
normalization is the coefficient of the kinetic density in `scalarEq`. -/
def Small (c : ℝ) (d : State) (P : Tensor R) : Prop :=
  ∀ x, Cap x (((2/c)*Real.exp (-d.1)) • P) (1/40000)

theorem atlas_margin (hd : Ball s u.t d) {A : Tensor R} (ha : ∀ x, Cap x A (2*u.M)) :
    ∀ x, Cap x (((2/c)*Real.exp (-d.1)) • (Real.exp (-(2*d.1)) • u.K d + A)) (1/80000) := by
  let ρ := param s u.t (weaken d)
  have h₁ : rawD s c u.t ρ = (2/c)*Real.exp (-d.1) := hd.relaxed.amount c
  have h₂ : rawP u.k s u.t ρ = Real.exp (-(2*d.1)) • u.K d := hd.relaxed.momentum u.k
  have h₃ : |rawD s c u.t ρ| ≤ u.D := by
    have e := u.bounds.factor.eval ρ 0
    simpa only [map_smul,map_one,smul_eq_mul,mul_one] using e
  have h₄ := TorusMetric.small u.bounds
  have h₅ : |rawD s c u.t ρ| * (3*u.M) ≤ u.D*(3*u.M) :=
    mul_le_mul_of_nonneg_right h₃ (by have := u.bounds.rad.pos; positivity)
  intro x
  rw [← h₁,← h₂]
  have hp : Cap x (rawP u.k s u.t ρ) (u.M^2) :=
    fun i j => (u.bounds.data i j).eval ρ x
  have hg := (hp.plus (ha x)).le (show u.M^2+2*u.M ≤ 3*u.M by
    nlinarith [u.bounds.rad.pos,u.bounds.rad.le])
  exact (cap_smul hg _).le (by linarith only [u.bounds.rad.pos,h₄,h₅])

theorem atlas_cap (hd : Ball s u.t d) {A : Tensor R} (ha : ∀ x, Cap x A (2*u.M)) :
    Small c d (Real.exp (-(2*d.1)) • u.K d + A) :=
  fun x => (atlas_margin hd ha x).le (by norm_num)

theorem actual_margin (hd : Ball s u.t d) (x : Point) :
    Cap x (((2/c)*Real.exp (-d.1)) • u.P d) (1/80000) :=
  atlas_margin hd (fun y i j => (u.regular.cost i j).eval (param s u.t (weaken d)) y) x

theorem actual_small (hd : Ball s u.t d) : Small c d (u.P d) :=
  atlas_cap hd fun x i j => (u.regular.cost i j).eval (param s u.t (weaken d)) x

#print axioms cap_rate
#print axioms atlas_cap
#print axioms actual_small
end ADM.Quantum.TorusAtlas.Complementary
