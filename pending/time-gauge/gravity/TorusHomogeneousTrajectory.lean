import TorusHomogeneousLift

/-! # Local smooth homogeneous spacetimes inside the genuine infinite atlas -/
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
variable {ε : ℝ} {γ : ℝ → State}

/-- The scale moves at unit rate, and no wave is present in the
Hamilton vector field restricted to the homogeneous subspace. -/
def field (u : Atlas s c) (d : State) :=
  includeFinite ∅ (u.flow ∅ (project ∅ d))

theorem field_rate (hd : Ball s u.t d) (hp : Pure d) : Rate u d (field u d) := by
  have h := full_rate u (project ∅ d) (hd.truncate ∅)
  change Rate u (cutoff ∅ d) (field u d) at h
  rwa [hp.truncate] at h

theorem field_smooth (hd : Ball s u.t d) : ContDiffAt ℝ ∞ (field u) d := by
  have hf := (flow_smooth u (e := project ∅ d) (hd.truncate ∅)).comp d
    ((project ∅).contDiff.contDiffAt)
  exact (includeFinite ∅).contDiff.contDiffAt.comp d hf

structure Trajectory (u : Atlas s c) (d : State) (ε : ℝ) (γ : ℝ → State) : Prop where
  pos : 0 < ε
  initial : γ 0 = d
  inside : ∀ t ∈ Ioo (-ε) ε, Ball s u.t (γ t)
  pure : ∀ t ∈ Ioo (-ε) ε, Pure (γ t)
  ode : ∀ t ∈ Ioo (-ε) ε, HasDerivAt γ (field u (γ t)) t

namespace Trajectory

variable (h : Trajectory u d ε γ)
include h

theorem start : 0 ∈ Ioo (-ε) ε := ⟨neg_lt_zero.mpr h.pos,h.pos⟩

theorem smaller {δ : ℝ} (hδ : 0 < δ) (hle : δ ≤ ε) : Trajectory u d δ γ := by
  have he := Ioo_subset_Ioo (neg_le_neg hle) hle
  exact ⟨hδ,h.initial,fun t ht => h.inside t (he ht),fun t ht => h.pure t (he ht),
    fun t ht => h.ode t (he ht)⟩

theorem smooth : ContDiffOn ℝ ∞ γ (Ioo (-ε) ε) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun t ht => (h.ode t ht).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht => (h.ode t ht).differentiableAt.differentiableWithinAt,
      fun h => by simp at h,?_⟩
    refine ContDiffOn.congr (f := field u ∘ γ) ?_ (fun t ht => (h.ode t ht).deriv)
    intro t ht
    exact (contDiffAt_infty.mp (field_smooth (h.inside t ht)) n).comp_contDiffWithinAt t (ih t ht)

theorem time {t : ℝ} (ht : t ∈ Ioo (-ε) ε) : (γ t).1 = d.1 + t := by
  have h₁ (x : ℝ) (hx : x ∈ Ioo (-ε) ε) :
      HasDerivAt (fun y => (γ y).1) 1 x :=
    height.hasFDerivAt.comp_hasDerivAt x (h.ode x hx)
  exact isOpen_Ioo.eqOn_of_deriv_eq (g := fun y => d.1 + y) isPreconnected_Ioo
    (fun y hy => (h₁ y hy).differentiableAt.differentiableWithinAt)
    (fun y _ => ((hasDerivAt_id' y).const_add d.1).differentiableAt.differentiableWithinAt)
    (fun y hy => (h₁ y hy).deriv.trans ((hasDerivAt_id' y).const_add d.1).deriv.symm)
    h.start (by simp [h.initial]) ht

theorem rate {t : ℝ} (ht : t ∈ Ioo (-ε) ε) : Rate u (γ t) (field u (γ t)) :=
  field_rate (h.inside t ht) (h.pure t ht)

theorem vacuum {t : ℝ} (ht : t ∈ Ioo (-ε) ε) :
    LatticeExact.Vacuum c (u.z (γ t)) (u.W (γ t)) :=
  (h.pure t ht).vacuum (h.inside t ht)

/-- All spatial points and times, for any atlas gauge. -/
theorem adm (b : Gauge u) {t : ℝ} (ht : t ∈ Ioo (-ε) ε) : ADMAt b γ t := by
  have hv := eventually_mem_set.mpr (isOpen_Ioo.mem_nhds ht)
  exact adm_of_rate b (h.inside t ht) (h.smooth.contDiffAt (isOpen_Ioo.mem_nhds ht))
    (h.ode t ht) (hv.mono fun _ hy => h.vacuum hy) (h.rate ht)

end Trajectory

/-- Every homogeneous datum in the ball, with arbitrary small spatial metric
shear and momentum shear, admits a local solution. The finite ODE is
solved at the actual projected datum and lifted by the common atlas map. -/
theorem local_trajectory (u : Atlas s c) (hd : Ball s u.t d) (hp : Pure d) :
    ∃ (ε : ℝ) (γ : ℝ → State), Trajectory u d ε γ := by
  let e := project ∅ d
  have hm : Ball s u.t (includeFinite ∅ e) := hd.truncate ∅
  have hB : ∀ᶠ y in 𝓝 e, Ball s u.t (includeFinite ∅ y) :=
    (includeFinite ∅).continuous.continuousAt.eventually hm.nhds
  obtain ⟨ε,hε,_,_,h₀,Φ,_,hi,hφ,_,_⟩ := LatticeChart.local_ode_family
    ((flow_smooth u hm).of_le (show (1 : WithTop ℕ∞) ≤ ∞ by simp)) hB
  refine ⟨ε,fun t => includeFinite ∅ (Φ e t),hε,?_,fun t ht => (hφ e h₀ t ht).2,
    fun _ _ => pure_lift _,?_⟩
  · rw [hi e h₀]
    exact hp.truncate ∅
  · intro t ht
    have h' := (includeFinite ∅).hasFDerivAt.comp_hasDerivAt t (hφ e h₀ t ht).1
    simp only [field,project_include]
    exact h'

#print axioms field_rate
#print axioms Trajectory.adm
#print axioms local_trajectory

end ADM.Quantum.TorusAtlas.Homogeneous
