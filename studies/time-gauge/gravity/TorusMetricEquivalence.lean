import TorusMetricConstraint

/-! # Recover both complete ADM equations from the physical modes and the constraints -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open LatticeLift LatticeReduced
open LatticeChart (Mat Family Cost Mcost)
open LatticeAtlas (Free)
open TorusLapse (Bounded lapse)
open TorusMetric
open TorusModuli.Hamilton (motion motion_eq)
open EinsteinKinetic (T size scaled_q size_mul size_cancel lie_size T_scale T_scaleR)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c : ℝ} {d : State} {u : Atlas s c} (b : Gauge u)

open LatticeExact (Vacuum)
variable {A T : Tensor R}

theorem momentum_difference {F T' : Tensor R}
    (h : avg (pair F (momentumField d T)) = avg (pair F (momentumField d T'))) :
    avg (pair F (T-T')) = 0 := by
  unfold momentumField at h
  simp only [pair_add,map_add,add_left_inj,pair_rate,map_smul,smul_eq_mul] at h
  rw [pair_sub,map_sub,sub_eq_zero]
  exact mul_left_cancel₀ (Real.exp_pos _).ne' h

theorem Gauge.identification (hd : Ball s u.t d) (hv : Vacuum c (u.z d) (u.W d))
    (ht : Sym T) (hr : Reduced u d A T) (hl : Linearized u d (metricField u d A) T) :
    A = b.speed d ∧ T = b.momentum d := by
  have ha := b.metric_unique hd hr
  rw [ha] at hl
  refine ⟨ha,sub_eq_zero.mp ?_⟩
  have e (M : R) (U : Vec R) :
      avg (pair (T - b.momentum d) (motion (u.z d) M U (u.W d).P)) = 0 := by
    rw [sub_pair,map_sub,hl M U,b.linearized hv M U,sub_self]
  exact u.separates_modes hd
    (fun i j => congrArg₂ (· - ·) (ht i j) (b.sym d i j))
    (fun j => momentum_difference ((hr.force.1 j).trans ((b.momenta hd).1 j).symm))
    (fun i => momentum_difference ((hr.force.2 i).trans ((b.momenta hd).2 i).symm))
    (e _ _) (fun _ _ => e _ _) (fun _ _ _ => e _ _)

theorem Gauge.equivalence (hd : Ball s u.t d) (hv : Vacuum c (u.z d) (u.W d)) :
    Sym T ∧ Reduced u d A T ∧ Linearized u d (metricField u d A) T ↔
      A = b.speed d ∧ T = b.momentum d := by
  constructor
  · rintro ⟨ht,hr,hl⟩
    exact b.identification hd hv ht hr hl
  · rintro ⟨rfl,rfl⟩
    exact ⟨b.sym d,b.admissible hd,b.linearized hv⟩

theorem Atlas.unique_rates (u : Atlas s c) (hd : Ball s u.t d) (hc : u.charge d = 0) :
    ∃! p : Tensor R × Tensor R, Sym p.2 ∧ Reduced u d p.1 p.2 ∧
      Linearized u d (metricField u d p.1) p.2 := by
  obtain ⟨b⟩ := gauge_exists u
  have hv := (u.vacuum_iff hd).mpr hc
  exact ⟨(b.speed d,b.momentum d),⟨b.sym d,b.admissible hd,b.linearized hv⟩,
    fun _ h => Prod.ext ((b.equivalence hd hv).mp h).1 ((b.equivalence hd hv).mp h).2⟩

#print axioms Gauge.identification
#print axioms Gauge.equivalence
#print axioms Atlas.unique_rates

end ADM.Quantum.TorusAtlas
