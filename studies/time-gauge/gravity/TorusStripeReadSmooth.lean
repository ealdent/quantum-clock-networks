import TorusStripeReadIntegral
import TorusClipInvariant
import LatticeQuotientGeometry

/-! # The actual volume-weighted curvature on the weakened atlas -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Stripe
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
open LatticeCharge (Site)
open TorusQuantum (Mode)
open Clip (Window)
variable {s a H p : ℝ} {u : Atlas s (-4*H)} {d : State} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site}

open Local (JointAt TensorRegular)
open LatticeReduced (scaled_w)
open EinsteinKinetic (size)

def innerForm (u : Atlas s (-4*H)) (d : State) : Tensor R :=
  let L := act (u.πw d) (u.qw d)
  L - (half R * diag L) • (delta : Tensor R)

def innerDensity (u : Atlas s (-4*H)) (d : State) : R :=
  H • diag (act (mixedRicci (u.gw d)) (innerForm u d))

def innerClock (u : Atlas s (-4*H)) (d : State) := avg (innerDensity u d)

theorem inner_eq (u : Atlas s (-4*H)) (d : State) :
    innerClock u (weaken d) = reading u d := by
  have hx : (weaken d).1 = d.1 := by rw [weaken_apply]
  have hg : u.gw (weaken d) = u.z d := by rw [Atlas.gw,hx,Atlas.z,Atlas.core]
  have hq : u.qw (weaken d) = u.q d := by rw [Atlas.qw,hg,Atlas.q]
  have hp : u.pw (weaken d) = u.P d := by rw [Atlas.pw,hx,Atlas.P,Atlas.K,Atlas.Z]
  have hW : u.πw (weaken d) = (u.W d).P := by
    rw [Atlas.πw,hg,hp,Atlas.W,LatticeLift.initial]
  rw [innerClock,innerDensity,hg,innerForm,hq,hW,reading,integrand,secondForm]

private theorem inner_inverse (hd : Ball s u.t d) :
    JointAt d (fun y => (g (u.gw y)).w) := by
  intro x
  have hi := u.analytic_record u.bounds.inv hd x
  have he : ContDiffAt ℝ ω (fun y : State × Point => Real.exp (-(3*y.1.1))) (d,x) :=
    (contDiffAt_const.mul (contDiffAt_fst.comp (d,x) contDiffAt_fst)).neg.exp
  apply (he.mul hi).analyticAt.congr
  refine Eventually.of_forall fun y => ?_
  simp only [Atlas.gw,scaled_w,map_mul,Atlas.cw,size]
  exact congrArg (· * _) ((eval y.2).commutes _).symm

private theorem inner_ricci (hd : Ball s u.t d) (i j : I) :
    JointAt d (fun y => mixedRicci (u.gw y) i j) := by
  have hq : TensorRegular d u.gw (fun _ => metric.q) :=
    fun k l => Local.coordinate k l (fun x => u.analytic_qw hd x k l)
  have hb := Local.inverse_regular hq (Local.volume (Local.det_regular hq) (inner_inverse hd)).1
  have hr := Local.ricci_regular (Local.connection hq hb)
  have he : Local.Regular d u.gw (fun _ => act metric.b (ricci region.space metric.G) i j) := by
    unfold act
    apply Local.Regular.sum
    intro k
    exact (hb i k).mul (hr k j)
  simpa only [act,map_sum,map_mul,read_b,read_ricci,mixedRicci] using he.read

private theorem joint_three {f : State → I → R}
    (h : ∀ i, JointAt d (fun y => f y i)) : JointAt d (fun y => ∑ i, f y i) := by
  simp only [I,Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

private theorem inner_form (hd : Ball s u.t d) (i j : I) :
    JointAt d (fun y => innerForm u y i j) := by
  have hq (k l : I) : JointAt d (fun y => u.qw y k l) := fun x => u.analytic_qw hd x k l
  have hP (k l : I) : JointAt d (fun y => u.πw y k l) := fun x => u.analytic_πw hd x k l
  have hl (k l : I) : JointAt d (fun y => act (u.πw y) (u.qw y) k l) :=
    joint_three (fun n => (hP k n).mul (hq n l))
  have hh : JointAt d (fun _ => half R) := by
    intro x
    change AnalyticAt ℝ (fun _ => (1/2:ℝ)) (d,x)
    exact analyticAt_const
  have hd' : JointAt d (fun _ => (delta : Tensor R) i j) := by
    unfold delta
    split <;> first | exact JointAt.one | exact JointAt.zero
  exact (hl i j).sub ((hh.mul (joint_three fun k => hl k k)).mul hd')

theorem inner_smooth (hd : Ball s u.t d) : ContDiffAt ℝ 2 (innerClock u) d := by
  apply smooth_avg
  unfold innerDensity diag act
  apply JointAt.scale
  apply joint_three
  intro i
  apply joint_three
  intro j
  exact (inner_ricci hd i j).mul (inner_form hd j i)

theorem inner_compact (w : Window u a) :
    ∀ y ∈ Clip.compactSet s a, ContDiffAt ℝ 2 (innerClock u) y :=
  fun _ hy => inner_smooth (w.inside _ (Clip.compact_subset s a hy))

theorem inner_cont (w : Window u a) :
    ContinuousOn (innerClock u) (Clip.compactSet s a) :=
  fun _ hy => (inner_compact w _ hy).continuousAt.continuousWithinAt

open LatticeChart (shifted shifted_scale shifted_add shifted_delta translated_volumeCovector)

theorem reading_action (v : Point) {e f : TorusModuli.Input S}
    (he : Ball s u.t (includeFinite S e)) (hf : Ball s u.t (includeFinite S f))
    (h : f = TorusQuantum.action v e) :
    reading u (includeFinite S f) = reading u (includeFinite S e) := by
  obtain ⟨hx,hp⟩ := Clip.shift_coordinates v he hf h
  have hz := Clip.shift_correction v he hf h
  have h₁ : (includeFinite S f).1 = (includeFinite S e).1 := by rw [h]; rfl
  have hq : u.q (includeFinite S f) = shifted v (u.q (includeFinite S e)) := by
    rw [u.physical_metric,u.physical_metric,shifted_scale,shifted_add,shifted_delta,hx,h₁]
  apply reading_shift hq
  have hP : u.P (includeFinite S f) = shifted v (u.P (includeFinite S e)) := by
    rw [Atlas.P,Atlas.P,shifted_add,shifted_scale,hp,hz,h₁]
  change (-4*H:ℝ) • (volumeCovector (u.z (includeFinite S f)) 1).1 + u.P (includeFinite S f) =
    shifted v ((-4*H:ℝ) • (volumeCovector (u.z (includeFinite S e)) 1).1 + u.P (includeFinite S e))
  rw [translated_volumeCovector (z:=u.z (includeFinite S f)) (w:=u.z (includeFinite S e)) hq,
    hP,shifted_add,shifted_scale]

#print axioms inner_eq
#print axioms inner_compact
#print axioms reading_action

end ADM.Quantum.TorusAtlas.Stripe
