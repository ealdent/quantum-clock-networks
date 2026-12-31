import SliceBranchSymbolFrame

/-! # A branch-independent fixed detector for the spatial metric up to scale -/
noncomputable section
namespace ADM.Slice.Branch.Geometry
open Set Filter Quantum
open Quantum.AntiWick.Infinite (AllMode)
open Quantum.AntiWick.Infinite.Packet (Labels)
open Quantum.Motion (Launch label)
open Quantum.TorusAtlas (Atlas Gauge Ball)
open Quantum.TorusAtlas.Clip (Window compact compactSet mem_compactSet compact_subset domain_iff)
open Quantum.Osgood (Detector shearX shearP shearX_canonical shearP_canonical)
open TorusSpace (eval)
open Fiber (clipped clipped_mem clipped_eq clipped_continuous)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1300000

variable {s c a p p₁ p₂ T ε T₁ ε₁ T₂ ε₂ t : ℝ} {j : Fin 5} {u : Atlas s c}
  {γ γ₁ γ₂ : ℝ → TorusAtlas.State}


open Pair
open Sample.Binary (coord)

private theorem scaled_q (w : Window u a) (ρ : TorusQuantum.Width) (ht : |t| ≤ a) (z : Labels) :
    u.q (data s a ρ (fixed t) z) = Real.exp (2*t) • u.q (data s a ρ (fixed 0) z) := by
  have hd (r : ℝ) := w.inside _ (compact_subset s a (data_mem s w.pos ρ (fixed r) z))
  rw [u.decoded_metric (hd t),u.decoded_metric (hd 0),← mul_smul,← Real.exp_add]
  have hz : |(0:ℝ)| ≤ a := by rw [abs_zero]; exact w.pos.le
  simp only [data,fixed,clipped_eq ht,clipped_eq hz,add_zero]
  rw [show 2 * (s+t) = 2*t + 2*s by ring]

private theorem scaled_b (w : Window u a) (ρ : TorusQuantum.Width) (ht : |t| ≤ a) (z : Labels) :
    (g (u.z (data s a ρ (fixed t) z))).b =
      Real.exp (-(2*t)) • (g (u.z (data s a ρ (fixed 0) z))).b := by
  let m := g (u.z (data s a ρ (fixed t) z))
  let n := g (u.z (data s a ρ (fixed 0) z))
  have hq : m.q = EinsteinKinetic.size (2*t) • n.q :=
    (scaled_q w ρ ht z).trans (EinsteinKinetic.T_scale _ _)
  have he : act m.q (EinsteinKinetic.size (-(2*t)) • n.b) = ADM.delta := by
    rw [hq,act_scale,scale_act,n.reverse,← mul_smul,EinsteinKinetic.size_cancel,one_smul]
  change m.b = Real.exp (-(2*t)) • n.b
  rw [EinsteinKinetic.T_scale]
  change m.b = EinsteinKinetic.size (-(2*t)) • n.b
  calc
    _ = act m.b ADM.delta := (act_delta _).symm
    _ = _ := by rw [← he,← act_assoc,m.inverse,delta_act]

theorem spatial_factor (w : Window u a) (ρ : TorusQuantum.Width) (ht : |t| ≤ a)
    (z : Labels) (x : X) (i k : I) :
    ((spatial u x i k).detector w ρ (fixed t)).value z =
      Real.exp (2*t) * ((spatial u x i k).detector w ρ (fixed 0)).value z := by
  change eval x (u.q (data s a ρ (fixed t) z) i k) =
    Real.exp (2*t) * eval x (u.q (data s a ρ (fixed 0) z) i k)
  rw [scaled_q w ρ ht z,Pi.smul_apply,Pi.smul_apply,map_smul,smul_eq_mul]

theorem inverse_factor (w : Window u a) (ρ : TorusQuantum.Width) (ht : |t| ≤ a)
    (z : Labels) (x : X) (i k : I) :
    ((inverse u x i k).detector w ρ (fixed t)).value z =
      Real.exp (-(2*t)) * ((inverse u x i k).detector w ρ (fixed 0)).value z := by
  change eval x ((g (u.z (data s a ρ (fixed t) z))).b i k) =
    Real.exp (-(2*t)) * eval x ((g (u.z (data s a ρ (fixed 0) z))).b i k)
  rw [scaled_b w ρ ht z,Pi.smul_apply,Pi.smul_apply,map_smul,smul_eq_mul]

/-- A fixed detector, a known scalar factor and no calibration of the launch. -/
theorem spatial_at (q : Launch u a j p T ε γ) (w : Window u a) (b : Gauge u)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ht : |t| ≤ T) (x : X) (i k : I) :
    Real.exp (2*t) * ((spatial u x i k).detector w ρ (fixed 0)).value (label β ρ γ t) =
      (Einstein.segmentFrame b (Signal.segment q)).g (t,x) (tiltAxis (some i)) (tiltAxis (some k)) := by
  rw [← spatial_factor w ρ (ht.trans q.segment.interval)]
  exact (represents q w b β ρ (fixed t) ht rfl).lower x i k

theorem inverse_at (q : Launch u a j p T ε γ) (w : Window u a) (b : Gauge u)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ht : |t| ≤ T) (x : X) (i k : I) :
    Real.exp (-(2*t)) * ((inverse u x i k).detector w ρ (fixed 0)).value (label β ρ γ t) =
      (Einstein.segmentFrame b (Signal.segment q)).up (jet (horizontal t) x) (coord k) i := by
  rw [← inverse_factor w ρ (ht.trans q.segment.interval)]
  exact (represents q w b β ρ (fixed t) ht rfl).upper x i k

#print axioms spatial_factor
#print axioms inverse_factor
#print axioms spatial_at
#print axioms inverse_at
end ADM.Slice.Branch.Geometry
