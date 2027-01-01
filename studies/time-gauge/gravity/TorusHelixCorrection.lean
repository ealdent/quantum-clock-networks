import TorusHelixGauge
import TorusRatePhysical

/-! # Exact derivative of the canonical momentum translation -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Helix
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000

variable {s c : ℝ} {u : Atlas s c} {d : State} {z : Q}
  {A B : Tensor R} {x y : R}

open TorusModuli.Hamilton.Force (correction)
open Wheeler

theorem correction_formula (z : Q) (c : ℝ) (ha : Sym A) :
    correction c z A =
      c • ((half R * (g z).dv (ADM.both (g z).b A)) • (g z).b -
        (half R * (g z).v) • (ADM.both (g z).b A)) := by
  let f := pack (A,(0:R))
  have hb (i j : I) :
      region.velocity z (Quantum.metric.b i j) f = -(ADM.both (g z).b A i j) := by
    have e := (region.prolong z f).inverse_j Quantum.metric (g z)
      (metric_prolongation z f) (read_b z)
    rw [show f = pack (A,0) from rfl,project_pack (A,0) ha,unpack_pack] at e
    exact congrArg Prod.snd (congrFun (congrFun e i) j)
  have hv : region.velocity z Quantum.metric.v f = (g z).dv (ADM.both (g z).b A) := by
    rw [velocity_v,show f = pack (A,0) from rfl,project_pack (A,0) ha,unpack_pack]
  have hr : region.read z (half L) = half R := (region.read z).commutes _
  have he : region.velocity z (half L) f = 0 := region.velocity_real z f (1/2)
  apply congrArg (c • ·)
  funext i j
  change region.velocity z (region.momenta Quantum.metric.v (some (i,j))) f =
    half R * (g z).dv (ADM.both (g z).b A) * (g z).b i j -
      half R * (g z).v * (ADM.both (g z).b A i j)
  rw [Local.volume_gradient,Region.velocity_mul,Region.velocity_mul,he,hv,hb,
    map_mul,hr,read_v,read_b]
  ring

theorem correction_shape (c : ℝ) (hq : Shape (g z).q) (ha : Shape A) :
    Shape (correction c z A) := by
  rw [correction_formula z c ha.sym]
  have hi := shape_inverse hq
  have ht := hi.both ha
  have hv := scalar_half.mul (scalar_v hq)
  have he : Scalar ((g z).dv (ADM.both (g z).b A)) := hv.mul (hq.pair ht)
  exact ((hi.smul (scalar_half.mul he)).sub (ht.smul hv)).scale c

#print axioms correction_formula
#print axioms correction_shape

end ADM.Quantum.TorusAtlas.Helix
