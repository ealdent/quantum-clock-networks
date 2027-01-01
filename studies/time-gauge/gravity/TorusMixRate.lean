import TorusMixSupport

/-! # Mixed force and actual initial rates for arbitrary chart directions -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Mix
open TorusSpace Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

open ScaleTT (waveRay₁ waveRay₂ waveRay₃ waveSites waveSum rayCosine)
open EinsteinVertex (wave₁ wave₂ wave₃ k₁ k₂ k₃ A₁ A₂ A₃)
open LatticeTT (TT tensor freq)
open LatticeShear (bending)
open LatticeCharge (idx)
open LatticeLift
open Response (Evolution window)

variable {S T : Finset Site} {s r c : ℝ} {n : ℕ}

/-- Oscillatory and homogeneous displacements are both allowed. -/
def momentum (x : Coord S) : Input S →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun d => coordPair d.2.2 x
    map_add' := by
      intro y z
      rw [Prod.snd_add,Prod.snd_add,← field_pair,field_add,add_pair,map_add,field_pair,field_pair]
    map_smul' := by
      intro a y
      rw [Prod.smul_snd,Prod.smul_snd,← field_pair,field_scale,rate_pair,map_smul,field_pair]
      rfl }

/-- Parameter a is wave amplitude. Time on a trajectory is elapsed log scale. -/
def initial (r : ℝ) (p : Coord S) (a : ℝ) : Input S := (r,0,a • p)

theorem init_limit (r : ℝ) (p : Coord S) :
    Tendsto (initial r p) (𝓝 0) (𝓝 (r,0,0)) := by
  have h : Continuous (initial r p) := by unfold initial; fun_prop
  simpa [initial] using h.tendsto 0

theorem neutral (r : ℝ) (p : Coord S) (a : ℝ) : moment (initial r p a) = 0 := by
  funext j
  rw [moment,LatticeChart.moment_coord_sum]
  simp [initial,waves_apply]

def reading (u : Chart S s c) (θ : Tensor R) (d : Input S) := avg (pair θ (u.P d))

theorem reading_eq (u : Chart S s c) (x : Coord S) (d : Input S) :
    reading u (field x) d = Real.exp (-(2*d.1)) * momentum x d := by
  change avg (pair (field x) (u.P d)) = Real.exp (-(2*d.1)) * coordPair d.2.2 x
  rw [pair_comm,← u.test_P d x,← mul_assoc,← Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]

theorem orthogonal (p x : Coord S) (h : avg (pair (field x) (field p)) = 0)
    (r a : ℝ) : momentum x (initial r p a) = 0 := by
  change coordPair (a • p) x = 0
  rw [← field_pair,pair_comm,field_scale,pair_rate,map_smul,h,smul_zero]

theorem projected_force (u : Chart S s c) (h : Inside s u.t ((r,0,0) : Input S))
    (x p : Coord S) :
    Tendsto (fun a => momentum x (Response.flow u (initial r p a)) / a^2)
      (𝓝[≠] 0) (𝓝 (4/c * Real.exp (-(3*r)) * avg (bending (field x) (field p)))) := by
  have he := (u.metric_force h x p).const_mul (4/c)
  rw [LatticeReduced.dual,bending_scale,map_smul,smul_eq_mul,← mul_assoc (Real.exp r),
    sq,← Real.exp_add,← Real.exp_add,show r + (-(2*r) + -(2*r)) = -(3*r) by ring,
    ← mul_assoc] at he
  refine he.congr (fun a => ?_)
  change _ = coordPair (Response.flow u (r,0,a • p)).2.2 x / a^2
  rw [Response.flow,Response.momentum_pair]
  ring

theorem reading_velocity (u : Chart S s c) {x p : Coord S}
    (h : avg (pair (field x) (field p)) = 0) {a ε : ℝ} {γ : ℝ → Input S}
    (he : Evolution u (initial r p a) ε γ) :
    HasDerivAt (fun t => reading u (field x) (γ t))
      (Real.exp (-(2*r)) * momentum x (Response.flow u (initial r p a))) 0 := by
  have ht : HasDerivAt (fun t => (γ t).1) 1 0 :=
    (lengthAngle S).hasFDerivAt.comp_hasDerivAt 0 (he.ode 0 he.start)
  have hp : HasDerivAt (fun t => momentum x (γ t))
      (momentum x (Response.flow u (γ 0))) 0 :=
    (momentum x).hasFDerivAt.comp_hasDerivAt 0 (he.ode 0 he.start)
  simp_rw [reading_eq]
  convert (ht.const_mul 2).neg.exp.mul hp using 1
  rw [Pi.neg_apply,he.initial,orthogonal p x h r a,mul_zero,zero_add]
  unfold initial
  rfl

theorem measured_force (u : Chart S s c) (h : Inside s u.t ((r,0,0) : Input S))
    (x p : Coord S) :
    Tendsto (fun a => Real.exp (-(2*r)) * momentum x (Response.flow u (initial r p a)) / a^2)
      (𝓝[≠] 0) (𝓝 (4/c * Real.exp (-(5*r)) * avg (bending (field x) (field p)))) := by
  have he := (projected_force u h x p).const_mul (Real.exp (-(2*r)))
  rw [← mul_assoc, mul_left_comm (Real.exp (-(2*r))),← Real.exp_add,
    show -(2*r) + -(3*r) = -(5*r) by ring] at he
  exact he.congr (fun _ => (mul_div_assoc _ _ _).symm)

#print axioms projected_force
#print axioms reading_velocity
#print axioms measured_force
/-- A nonzero off-support kinetic contraction gives a nonzero actual
initial derivative and then a nonzero reading at small punctured times.
The neighborhood in time may depend on the incoming amplitude. -/
theorem generated (u : Chart S s c) (h : Inside s u.t ((r,0,0) : Input S))
    (x p : Coord S) (ho : avg (pair (field x) (field p)) = 0)
    (hf : avg (bending (field x) (field p)) ≠ 0) :
    ∀ᶠ a in 𝓝[≠] (0:ℝ), momentum x (Response.flow u (initial r p a)) ≠ 0 ∧
      ∀ (ε : ℝ) (γ : ℝ → Input S), Evolution u (initial r p a) ε γ →
        deriv (fun t => reading u (field x) (γ t)) 0 ≠ 0 ∧
        ∀ᶠ t in 𝓝[≠] (0:ℝ), t ∈ window ε ∧ reading u (field x) (γ t) ≠ 0 := by
  have hn : 4/c * Real.exp (-(3*r)) * avg (bending (field x) (field p)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (div_ne_zero (by norm_num) u.branch) (Real.exp_pos _).ne') hf
  filter_upwards [(projected_force u h x p).eventually_ne hn] with a ha
  have hp : momentum x (Response.flow u (initial r p a)) ≠ 0 := by
    intro e
    rw [e,zero_div] at ha
    exact ha rfl
  refine ⟨hp,?_⟩
  intro ε γ he
  have hd := reading_velocity u ho he
  have hm := mul_ne_zero (Real.exp_pos (-(2*r))).ne' hp
  refine ⟨hd.deriv.symm ▸ hm,?_⟩
  filter_upwards [(hasDerivAt_iff_tendsto_slope.mp hd).eventually_ne hm,
    mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds he.start)] with t ht ht'
  refine ⟨ht',fun ez => ht ?_⟩
  rw [slope_def_field,ez,he.initial,reading_eq,orthogonal p x ho,mul_zero,sub_zero,zero_div]

#print axioms generated

end ADM.Quantum.TorusModuli.Mix
