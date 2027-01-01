import SliceBranchSymbol

/-! # All 27 geometric readouts use a single marked spatial point -/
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


open Quantum.TorusAtlas.Homogeneous (Pure)
open LatticeChart (shifted)
open TorusSpace (R eval_translate)
set_option maxRecDepth 4000

/-- The three geometric quantities at each ordered pair of spatial indices. -/
inductive Kind where
  | metric
  | inverse
  | curvature

namespace Kind

instance : Finite Kind := by
  let encode : Kind → Fin 3
    | .metric => 0
    | .inverse => 1
    | .curvature => 2
  refine Finite.of_injective encode ?_
  intro a b he
  cases a <;> cases b <;> first | rfl | (revert he; simp only [encode]; intro he; omega)

def reading (l : Kind) (u : Atlas s c) (x : X) (i k : I) : Reading u :=
  match l with
  | metric => spatial u x i k
  | inverse => Geometry.inverse u x i k
  | curvature => extrinsic u x i k

def sample (l : Kind) (f : Frame) (b : Gauge u) (γ : ℝ → TorusAtlas.State) (t : ℝ)
    (x : X) (i k : I) : ℝ :=
  match l with
  | metric => f.g (t,x) (tiltAxis (some i)) (tiltAxis (some k))
  | inverse => f.up (jet (horizontal t) x) (Sample.Binary.coord k) i
  | curvature => TorusAtlas.Spacetime.Geometry.connection b γ t x none (some i) (some k)

private theorem eval_origin {A : Tensor R} {x : X} (h : shifted x A = A)
    (i k : I) : eval x (A i k) = eval 0 (A i k) := by
  have he := congrArg (eval 0) (congrFun (congrFun h i) k)
  simpa only [shifted,eval_translate,zero_add] using he

/-- Homogeneity includes the trace correction and the restored volume
momentum, so one detector suffices at all spatial events. -/
theorem same (l : Kind) {d : TorusAtlas.State} (hp : Pure d) (hd : Ball s u.t d)
    (x : X) (i k : I) : (l.reading u x i k).value d = (l.reading u 0 i k).value d := by
  have hq := hp.metric_shift hd x
  have hw : eval x (g (u.z d)).w = eval 0 (g (u.z d)).w := by
    change (Real.sqrt (eval x (det (u.q d))))⁻¹ = (Real.sqrt (eval 0 (det (u.q d))))⁻¹
    simp only [det,map_mul,map_sub,map_add,eval_origin hq]
  cases l with
  | metric => exact eval_origin hq i k
  | inverse =>
    apply eval_origin
    change shifted x (invMetric (u.q d) (g (u.z d)).w) = invMetric (u.q d) (g (u.z d)).w
    have he : TorusSpace.translate x (g (u.z d)).w = (g (u.z d)).w := by
      apply TorusSpace.eval_ext
      intro y
      change (Real.sqrt (eval y (det (shifted x (u.q d)))))⁻¹ =
        (Real.sqrt (eval y (det (u.q d))))⁻¹
      rw [hq]
    conv_rhs => rw [← hq,← he]
    funext a b
    fin_cases a <;> fin_cases b <;> rfl
  | curvature =>
    have hm := hp.physical_shift hd x
    refine show eval x (second u d i k) = eval 0 (second u d i k) from ?_
    simp only [second,act,diag,Pi.smul_apply,Pi.sub_apply,smul_eq_mul,map_mul,map_sub,
      map_sum,eval_origin hq,eval_origin hm,hw]
    have ha (m n : I) : eval x ((ADM.delta : Tensor R) m n) = eval 0 ((ADM.delta : Tensor R) m n) :=
      eval_origin (LatticeChart.shifted_delta x) m n
    have hh : eval x (half R) = eval 0 (half R) := rfl
    simp only [ha,hh]

theorem realize (l : Kind) {w : Window u a} {ρ : TorusQuantum.Width} {τ : Stamp}
    {z : Labels} {f : Frame} {b : Gauge u} (h : Represents w ρ τ z f b γ t)
    (x : X) (i k : I) :
    ((l.reading u 0 i k).detector w ρ τ).value z = l.sample f b γ t x i k := by
  have hd := w.inside _ (compact_subset s a (data_mem s w.pos ρ τ z))
  have hp : Pure (data s a ρ τ z) := ⟨rfl,rfl⟩
  have he : ((l.reading u x i k).detector w ρ τ).value z =
      ((l.reading u 0 i k).detector w ρ τ).value z := l.same hp hd x i k
  rw [← he]
  cases l
  · exact h.lower x i k
  · exact h.upper x i k
  · exact h.normal x i k

#print axioms same
#print axioms realize
end Kind
end ADM.Slice.Branch.Geometry
