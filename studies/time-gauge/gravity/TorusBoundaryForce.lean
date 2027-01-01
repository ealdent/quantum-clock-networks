import TorusSignalPressure
import TorusMixData

/-! # Kinetic cubic on the full reduced atlas evaluated on three wave directions -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (third third_cont inject inject_derivative inject_origin third_of_force)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable {S : Finset Site}

open TorusModuli (Input field field_trig)
open LatticeLift LatticeReduced
open LatticeShear (bending)

def fromP (p : TorusModuli.Coord S) := inject S (0,0,p)
def fromQ (x : TorusModuli.Coord S) := inject S (0,x,0)

theorem mixed (u : Atlas s c) (p x : TorusModuli.Coord S) :
    third u.hw (s,0,0) (fromP p) (fromP p) (fromQ x) =
      2 * (Real.exp (-(3*s)) * kineticCubic (field x) (field p)) := by
  obtain ⟨v⟩ := TorusModuli.chart_exists S s u.branch
  have hK : kineticCubic (field x) (field p) = avg (bending (field x) (field p)) := by
    have hp := field_trig p
    rw [kineticCubic,pair_add,pair_act_right (field p) (field x) (field p),
      pair_act (field p) (field p) (field x),sym_transpose hp.sym,
      bending,hp.trace,zero_mul,sub_zero,← two_mul,pair_comm (act (field p) (field p)) (field x)]
  have h := v.metric_force v.near.self_of_nhds x p
  rw [dual,TorusModuli.bending_scale,map_smul,smul_eq_mul,← mul_assoc,sq,
    ← Real.exp_add,← Real.exp_add,show s + (-(2*s) + -(2*s)) = -(3*s) by ring,← hK] at h
  refine third_of_force (u.analytic_hw u.near.self_of_nhds).contDiffAt (h.congr' ?_)
  let e : ℝ → Input S := fun t => (s,0,t • p)
  have ht : Tendsto e (𝓝[≠] 0) (𝓝 (s,0,0)) := by
    have he : Continuous e := by unfold e; fun_prop
    simpa [e] using (he.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
  filter_upwards [ht.eventually (inject_derivative u v)] with t hv
  change fderiv ℝ v.H (e t) (0,x,0) / t^2 = _
  have ee : e t = (s,0,0) + t • ((0,0,p) : Input S) := by
    simp [e,Prod.smul_mk,Prod.mk_add_mk]
  rw [hv,ee,map_add,map_smul,inject_origin]
  rfl

#print axioms mixed

end ADM.Quantum.TorusAtlas.Clip.Boundary
