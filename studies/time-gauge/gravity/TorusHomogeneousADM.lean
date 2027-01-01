import TorusHomogeneousRegular

/-! # From a smooth constrained trajectory to ADM Hamilton equations -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Homogeneous
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open TensorForm (Index)
open LatticeLift LatticeReduced
open LatticeAtlas (Free Sequence coefficient site)
open TorusModuli (Hom Input)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1200000
variable {s c : ℝ} {u : Atlas s c} {d : State}

open TorusMetric
open TorusModuli.Hamilton (motion)
open EinsteinKinetic (MatJet)
variable {γ : ℝ → State} {τ : ℝ} {v : State}

/-- Full lapse and shift equations for the metric and the shifted momentum.
The operator `normalForce` uses the variational derivative of the actual
smeared ADM generator, including the shift and volume-gradient translation. -/
structure ADMAt (b : Gauge u) (γ : ℝ → State) (τ : ℝ) : Prop where
  inside : Ball s u.t (γ τ)
  vacuum : LatticeExact.Vacuum c (u.z (γ τ)) (u.W (γ τ))
  regular : RegularAt b γ τ
  oriented : ∀ x, c * eval x (b.N (γ τ)) < 0
  metric : ∀ i j x, HasDerivAt (fun r => eval x (u.q (γ r) i j))
    (eval x (motion (u.z (γ τ)) (b.N (γ τ)) (b.shift (γ τ)) (u.W (γ τ)).P i j)) τ
  momentum : ∀ i j x, HasDerivAt (fun r => eval x (u.P (γ r) i j))
    (eval x (normalForce u (γ τ) (b.N (γ τ)) (b.shift (γ τ)) i j)) τ

private theorem on_curve {G : State → Tensor R} {A : Tensor R}
    (hd : ∀ x i j, AnalyticAt ℝ (read G i j) (γ τ,x)) (hγ : HasDerivAt γ v τ)
    (hl : ∀ i j x, HasDerivAt (fun r : ℝ => eval x (G (γ τ + r • v) i j))
      (eval x (A i j)) 0) (i j : I) (x : Point) :
    HasDerivAt (fun r => eval x (G (γ r) i j)) (eval x (A i j)) τ := by
  let f := fun d : State => eval x (G d i j)
  have hf : DifferentiableAt ℝ f (γ τ) := by
    have hl : DifferentiableAt ℝ (fun y : State => (y,x)) (γ τ) :=
      differentiableAt_id.prodMk (differentiableAt_const _)
    have e := (hd x i j).differentiableAt.comp (γ τ) hl
    exact e
  have ha : HasDerivAt (fun r : ℝ => γ τ + r • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add (γ τ)
  have hf' : HasFDerivAt f (fderiv ℝ f (γ τ)) (γ τ + (0 : ℝ) • v) := by
    simpa only [zero_smul,add_zero] using hf.hasFDerivAt
  have ht := hf'.comp_hasDerivAt 0 ha
  have e := ht.unique (hl i j x)
  rw [← e]
  have h := hf.hasFDerivAt.comp_hasDerivAt τ hγ
  exact h

private theorem recenter {f : ℝ → ℝ} {a : ℝ} (h : HasDerivAt f a τ) :
    HasDerivAt (fun t => f (τ+t)) a 0 := by
  have h' : HasDerivAt f a (τ+0) := by simpa using h
  simpa only [Function.comp_def,mul_one] using
    h'.comp 0 ((hasDerivAt_id' (0:ℝ)).const_add τ)

/-- This implication does not assume homogeneity. The inputs are a smooth
curve, actual vacuum constraints on a time neighborhood, and the reduced
Hamilton equations tested in all five shear and every nonzero wave slot. -/
theorem adm_of_rate (b : Gauge u) (hd : Ball s u.t (γ τ))
    (hg : ContDiffAt ℝ ∞ γ τ) (hγ : HasDerivAt γ v τ)
    (hv : ∀ᶠ r in 𝓝 τ, LatticeExact.Vacuum c (u.z (γ r)) (u.W (γ r)))
    (hr : Rate u (γ τ) v) : ADMAt b γ τ := by
  obtain ⟨T,hT⟩ := tensor_jet (f := u.P) (u.analytic_P hd) v
  have hq := on_curve (G := u.q) (A := u.tangent (γ τ) v) (u.analytic_q hd) hγ
    (u.has_tangent hd v)
  have he : u.tangent (γ τ) v = metricField u (γ τ) (frame v.2.1) := by
    rw [Atlas.tangent,hr.scale,mul_one,add_comm]
    rfl
  rw [he] at hq
  have hp := on_curve (G := u.P) (A := T) (u.analytic_P hd) hγ
    (fun i j x => (hT i j).base.pointwise x)
  have hs : HasDerivAt (fun t : ℝ => τ+t) 1 0 := (hasDerivAt_id' (0:ℝ)).const_add τ
  have hs' : ContDiffAt ℝ ∞ (fun t : ℝ => γ (τ+t)) 0 := by
    have hg' : ContDiffAt ℝ ∞ γ (τ+0) := by simpa using hg
    exact hg'.comp 0 (contDiffAt_const.add contDiffAt_id)
  have h0 : Ball s u.t (γ (τ+0)) := by simpa using hd
  have hR := path_regular (γ := fun t => γ (τ+t)) b h0 hs'
  have hv' : ∀ᶠ t in 𝓝 (0:ℝ), LatticeExact.Vacuum c (u.z (γ (τ+t))) (u.W (γ (τ+t))) :=
    hs.continuousAt.eventually (by simpa using hv)
  have eq := (b.full_iff (z := fun t => u.z (γ (τ+t))) (p := fun t => u.P (γ (τ+t)))
    (hs := fun t => u.sym (γ (τ+t))) (A := frame v.2.1) (T := T)
    hd (by simp) (by simp) hv' hR.metric hR.shifted
    (fun i j x => recenter (hq i j x)) (fun i j x => recenter (hp i j x))).mp
      (hr.reduced hd hT)
  rw [eq.1] at hq
  rw [eq.2] at hp
  exact ⟨hd,hv.self_of_nhds,path_regular b hd hg,b.oriented _,hq,hp⟩

#print axioms adm_of_rate

end ADM.Quantum.TorusAtlas.Homogeneous
