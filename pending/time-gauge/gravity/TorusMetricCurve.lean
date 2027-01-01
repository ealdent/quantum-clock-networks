import TorusMetricEquivalence

/-! # The full field equations on smooth vacuum paths through a single atlas point -/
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
open EinsteinKinetic (MatJet)
open TorusModuli.Hamilton (vacuum_derivative)
variable {A T : Tensor R} {z : ℝ → Q} {p : ℝ → Tensor R} {hs : ∀ t, Sym (p t)}

private theorem transport {q : Q} {P : Tensor R} {h : Sym P}
    (hq : q = u.z d) (hp : P = u.P d) (hv : Vacuum c q (initial q c P h))
    (ht : ∀ M U, avg (pair T (motion q M U (initial q c P h).P)) =
      avg (pair (TorusModuli.Hamilton.momentumRate c q P h M U) A)) :
    Vacuum c (u.z d) (u.W d) ∧ Linearized u d A T := by
  subst q P
  exact ⟨hv,ht⟩

theorem metricField_injective (u : Atlas s c) (d : State) :
    Function.Injective (metricField u d) := by
  intro A B h
  funext i j
  apply eval_ext
  intro x
  have e := congrArg (fun v : Tensor R => eval x (v i j)) h
  simp only [metricField,Pi.add_apply,Pi.smul_apply,map_add,map_smul,smul_eq_mul,
    add_right_inj] at e
  exact mul_left_cancel₀ (Real.exp_pos _).ne' e

/-- Exact vacuum data are only needed along a germ of smooth fields.
Chart membership is required at the single instant being tested. -/
theorem Gauge.vacuum_curve (hd : Ball s u.t d) (hz : z 0 = u.z d) (hp : p 0 = u.P d)
    (hv : ∀ᶠ t in 𝓝 (0:ℝ), Vacuum c (z t) (initial (z t) c (p t) (hs t)))
    (hq : MatJet (fun t => (g (z t)).q) (metricField u d A)) (hP : MatJet p T) :
    Reduced u d A T ↔ metricField u d A = b.metric d ∧ T = b.momentum d := by
  obtain ⟨hv₀,hl⟩ := transport hz hp hv.self_of_nhds (vacuum_derivative hv hq hP)
  constructor
  · intro hr
    have he := b.identification hd hv₀ (TorusModuli.Hamilton.Force.sym_jet hs hP) hr hl
    exact ⟨by rw [he.1,metricField,b.advance],he.2⟩
  · rintro ⟨ha,ht⟩
    have e : A = b.speed d := metricField_injective u d (ha.trans (b.advance d))
    rw [e,ht]
    exact b.admissible hd

#print axioms metricField_injective
#print axioms Gauge.vacuum_curve

end ADM.Quantum.TorusAtlas
