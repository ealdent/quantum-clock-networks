import TorusComplementCaps
import TorusAtlasUnique
import TorusAtlasRead
import TorusMetricField
import TorusAtlasCharge

/-! # Identification of smooth momenta with the analytic chart on the selected branch -/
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
variable {P : Tensor R}

/-- Exact agreement of all five homogeneous shear readings and all nonzero
TT wave readings in the logarithmic scale coordinates. -/
def Reads (d : State) (P : Tensor R) : Prop :=
  (∀ j, avg (pair (TorusModuli.basis j) P) = Real.exp (-(2*d.1)) * d.2.2.1 j) ∧
  (∀ i, avg (pair (atomTT i) P) = Real.exp (-(2*d.1)) * coefficient d.2.2.2 i)

theorem actual_reads (hd : Ball s u.t d) : Reads d (u.P d) := by
  refine ⟨u.readHom hd,fun i => ?_⟩
  rw [← field_pair,atom_pack]
  exact u.readP hd i

theorem reads_iff (hd : Ball s u.t d) (hp : Sym P) :
    Reads d P ↔ Complement (P-u.P d) := by
  have h := actual_reads hd
  constructor
  · intro e
    refine ⟨fun i j => by simp only [Pi.sub_apply,hp i j,u.sym d i j],Project.cut_iff.mpr ?_⟩
    constructor
    · intro i
      rw [pair_sub,map_sub,e.1,h.1,sub_self]
    intro i
    rw [pair_sub,map_sub,e.2,h.2,sub_self]
  intro e
  obtain ⟨b,w⟩ := Project.cut_iff.mp e.cut
  refine ⟨fun i => ?_,fun i => ?_⟩
  · specialize b i
    rwa [pair_sub,map_sub,h.1,sub_eq_zero] at b
  specialize w i
  rwa [pair_sub,map_sub,h.2,sub_eq_zero] at w

theorem midpoint_cap (hd : Ball s u.t d) (hb : Small c d P) (x : Point) :
    Cap x (errorRate (u.core d) (u.X d) ((2/c)*Real.exp (-d.1)) (mid P (u.P d))) (1/400) :=
  cap_rate (u.metric d) (u.cap d x) (u.bounds.inv.eval (param s u.t (weaken d)) x)
    (hb x) (actual_small hd x)

theorem chart_estimate (hd : Ball s u.t d) (hp : Sym P) (hr : Reads d P) (hb : Small c d P) :
    (103/400:ℝ)^2 * avg (pair (P-u.P d) (P-u.P d)) ≤
      residualNormSq (scalarEq (u.core d) ((2/c)*Real.exp (-d.1)) P) (vectorEq (u.core d) P) := by
  have e := stability (u.metric d) (u.freeX d) (n:=1/400) (by norm_num) (by norm_num)
    (fun x => (u.cap d x).le (by norm_num)) (midpoint_cap hd hb) ((reads_iff hd hp).mp hr)
  rw [u.scalar hd,funext (u.vector hd),sub_zero,show (fun _ : I => (0:R)) = (0:Vec R) from rfl,
    sub_zero,show (1-297*(1/400):ℝ) = 103/400 by norm_num] at e
  exact e

theorem chart_unique (hd : Ball s u.t d) (hp : Sym P) (hr : Reads d P) (hb : Small c d P)
    (hs : scalarEq (u.core d) ((2/c)*Real.exp (-d.1)) P = 0)
    (hv : ∀ j, vectorEq (u.core d) P j = 0) : P = u.P d :=
  smooth_unique (u.metric d) (u.freeX d) (n:=1/400) (by norm_num) (by norm_num)
    (fun x => (u.cap d x).le (by norm_num)) (midpoint_cap hd hb) ((reads_iff hd hp).mp hr)
    (hs.trans (u.scalar hd).symm) (fun j => (hv j).trans (u.vector hd j).symm)

/-- For an arbitrary smooth candidate with the prescribed readings, the
full vacuum constraints hold exactly for the chart momentum with zero total
translation charge. No cost hypothesis is imposed on the candidate. -/
theorem vacuum_iff (hd : Ball s u.t d) (hp : Sym P) (hr : Reads d P) (hb : Small c d P) :
    Vacuum c (u.z d) (initial (u.z d) c P hp) ↔ P = u.P d ∧
      seriesCharge (coefficient d.2.1.2) (coefficient d.2.2.2) = 0 := by
  constructor
  · intro v
    have h := chart_unique hd hp hr hb (u.vacuum_scalar v) (u.vacuum_vector v)
    subst P
    exact ⟨rfl,(u.vacuum_series hd).mp v⟩
  rintro ⟨rfl,hv⟩
  exact (u.vacuum_series hd).mpr hv

#print axioms reads_iff
#print axioms chart_estimate
#print axioms chart_unique
#print axioms vacuum_iff
end ADM.Quantum.TorusAtlas.Complementary
