import LatticeAtlasAtlas

/-! # The common open ball in the normalized infinite Fourier coordinates -/
noncomputable section
namespace ADM.Quantum.LatticeAtlas
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open LatticeChart
open scoped ContDiff
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open TensorForm (Index K vector amplitude)
open LatticeTT (pol)
variable {s c t : ℝ} {d : State}

def angles (t : ℝ) (x : Sequence) : Sequence :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun i => Real.arcsin (x i / t),continuous_of_discreteTopology⟩ Real.pi (by
      intro i j
      rw [Real.dist_eq,abs_le]
      change -Real.pi ≤ Real.arcsin (x i / t) - Real.arcsin (x j / t) ∧
        Real.arcsin (x i / t) - Real.arcsin (x j / t) ≤ Real.pi
      constructor <;> linarith [Real.neg_pi_div_two_le_arcsin (x i / t),
        Real.neg_pi_div_two_le_arcsin (x j / t),Real.arcsin_le_pi_div_two (x i / t),
        Real.arcsin_le_pi_div_two (x j / t)])

def param (s t : ℝ) (d : State) : State :=
  (Real.arcsin ((Real.exp (-d.1)-Real.exp (-s))/t),angles t d.2.1,angles t d.2.2)

structure Ball (s t : ℝ) (d : State) : Prop where
  radius : 0 < t
  scale : |Real.exp (-d.1)-Real.exp (-s)| < t
  x : ‖d.2.1‖ < t
  p : ‖d.2.2‖ < t

theorem ball_nhds (s : ℝ) (ht : 0 < t) : ∀ᶠ d in 𝓝 ((s,0,0):State), Ball s t d := by
  have h : Continuous (fun d : State => |Real.exp (-d.1)-Real.exp (-s)|) := by fun_prop
  have x : Continuous (fun d : State => ‖d.2.1‖) := by fun_prop
  have p : Continuous (fun d : State => ‖d.2.2‖) := by fun_prop
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds
    (show |Real.exp (-s)-Real.exp (-s)| < t by simp [ht])),
    x.continuousAt.eventually (gt_mem_nhds (show ‖(0:Sequence)‖ < t by simpa using ht)),
    p.continuousAt.eventually (gt_mem_nhds (show ‖(0:Sequence)‖ < t by simpa using ht))]
    with y hy hx hp
  exact ⟨ht,hy,hx,hp⟩

theorem Ball.height (e : Ball s t d) :
    redshift (Real.exp (-s)) altitude t (param s t d) = Real.exp (-d.1) := by
  change Real.exp (-s) + t * Real.sin (Real.arcsin ((Real.exp (-d.1)-Real.exp (-s))/t)) = _
  rw [arc_right e.radius e.scale,add_sub_cancel]

theorem Ball.amount (e : Ball s t d) (c : ℝ) :
    rawD s c t (param s t d) = (2/c)*Real.exp (-d.1) := by
  rw [rawD,LatticeChart.amount,e.height]

theorem Ball.position (e : Ball s t d) (i : Index) :
    t * (envelope i * Real.sin (position i (param s t d))) = coefficient d.2.1 i := by
  have a : |d.2.1 i| < t := (d.2.1.norm_coe_le_norm i).trans_lt e.x
  change t * (envelope i * Real.sin (Real.arcsin (d.2.1 i / t))) = _
  rw [mul_left_comm,arc_right e.radius a,coefficient]

theorem Ball.impulse (e : Ball s t d) (i : Index) :
    t * (envelope i * Real.sin (impulse i (param s t d))) = coefficient d.2.2 i := by
  have a : |d.2.2 i| < t := (d.2.2.norm_coe_le_norm i).trans_lt e.p
  change t * (envelope i * Real.sin (Real.arcsin (d.2.2 i / t))) = _
  rw [mul_left_comm,arc_right e.radius a,coefficient]

theorem Ball.momentum (e : Ball s t d) (k : Mat State) :
    rawP k s t (param s t d) = Real.exp (-(2*d.1)) • t • k (param s t d) := by
  rw [rawP,prepare,e.height,sq,← Real.exp_add,show -d.1 + -d.1 = -(2*d.1) by ring]

#print axioms ball_nhds
#print axioms Ball.momentum
end ADM.Quantum.LatticeAtlas
