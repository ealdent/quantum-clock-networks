import TorusComplementConnected

/-! # From one branch choice to an entire continuous family -/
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

open LatticeExact (Vacuum)
open LatticeAtlas (seriesCharge)
variable {Y : Type} [TopologicalSpace Y] [PreconnectedSpace Y]
  {p : Y → Tensor R} {v : Y → State} {y₀ : Y}

/-- The branch hypothesis at one parameter propagates by the gap, independently
of analyticity in space or time of the unknown momentum. -/
theorem along (hc : Joint p) (hv : Continuous (fun y => (v y).1))
    (hd : ∀ y, Ball s u.t (v y)) (ha : Small c (v y₀) (p y₀))
    (he : ∀ y, Small c (v y) (p y) → p y = u.P (v y)) :
    ∀ y, p y = u.P (v y) := by
  have ht (y : Y) (hy : Small c (v y) (p y)) : ∀ x,
      Cap x (((2/c)*Real.exp (-(v y).1)) • p y) (1/80000) := by
    rw [he y hy]
    exact actual_margin (hd y)
  have h : ∀ y, Small c (v y) (p y) :=
    (hc.scaled hv c).propagate (m:=1/80000) (n:=1/40000) (by norm_num) ha ht
  exact fun y => he y (h y)

theorem projected_along (hc : Joint p) (hv : Continuous (fun y => (v y).1))
    (hd : ∀ y, Ball s u.t (v y)) (ha : Small c (v y₀) (p y₀))
    (hp : ∀ y, Sym (p y)) (hr : ∀ y, Reads (v y) (p y))
    (h₁ : ∀ y, scalarEq (u.core (v y)) ((2/c)*Real.exp (-(v y).1)) (p y) = 0)
    (h₂ : ∀ y j, vectorEq (u.core (v y)) (p y) j = 0) :
    ∀ y, p y = u.P (v y) :=
  along hc hv hd ha fun y hb => chart_unique (hd y) (hp y) (hr y) hb (h₁ y) (h₂ y)

theorem vacuum_along (hc : Joint p) (hv : Continuous (fun y => (v y).1))
    (hd : ∀ y, Ball s u.t (v y)) (ha : Small c (v y₀) (p y₀))
    (hp : ∀ y, Sym (p y)) (hr : ∀ y, Reads (v y) (p y))
    (hw : ∀ y, Vacuum c (u.z (v y)) (initial (u.z (v y)) c (p y) (hp y))) :
    ∀ y, p y = u.P (v y) ∧
      seriesCharge (coefficient (v y).2.1.2) (coefficient (v y).2.2.2) = 0 := by
  have e := projected_along hc hv hd ha hp hr
    (fun y => u.vacuum_scalar (hw y)) (fun y => u.vacuum_vector (hw y))
  intro y
  exact (vacuum_iff (hd y) (hp y) (hr y) (by rw [e y]; exact actual_small (hd y))).mp (hw y)

#print axioms along
#print axioms projected_along
#print axioms vacuum_along
end ADM.Quantum.TorusAtlas.Complementary
