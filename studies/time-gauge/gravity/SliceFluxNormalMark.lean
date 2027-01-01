import SliceFluxNormalTime

/-! # Hypersurface commutator at a moving marked event -/
noncomputable section
namespace ADM.Slice.GraphFlux.ProperNormal
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum

set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}


def event (T : R) (x : Point) : ℝ × Point := (eval x T,x)
def readVector (F : R × Vec R) (x : Point) : ℝ × Point := (eval x F.1,valueAt F.2 x)

theorem tangent_deriv (T : R) (X : Vec R) (x : Point) :
    HasDerivAt (fun s => event T (trail X s x)) (readVector (tangent T X) x) 0 := by
  have hq := trail_tracks X
  have hh : HasDerivAt (fun s => eval (trail X s x) T) (eval x (adv X T)) 0 := by
    simpa only [zero_add] using material_deriv (Variation.const T) (hq.start x) (hq.tangent x)
  exact hh.prodMk (hq.tangent x)

variable {W W' M N : R} {U A J U' A' J' : ℝ → R} {ψ φ : ℝ → Point → Point}

theorem Tangent.embedding (q : Tangent T W W' M N U A J) (hq : Tracks (v T W M) ψ)
    (x : Point) :
    HasDerivAt (fun s => event (U s) (ψ s x)) (readVector (marked T W M) x) 0 :=
  (q.time hq x).prodMk (hq.tangent x)

/-- M acting on the N-motion minus N acting on M.
The resulting spacetime vector has no component normal to the graph. -/
theorem commutator (h : Spacelike T) (q : Tangent T W W' M N U A J)
    (p : Tangent T W W' N M U' A' J') (hq : Tracks (v T W M) ψ)
    (hp : Tracks (v T W N) φ) (x : Point) :
    HasDerivAt (fun s => readVector (marked (U s) (A s) (J s)) (ψ s x) -
      readVector (marked (U' s) (A' s) (J' s)) (φ s x))
      (readVector (tangent T (shift T W M N)) x) 0 := by
  have ht := (q.time_rate h hq x).fun_sub (p.time_rate h hp x)
  rw [← map_sub,time h] at ht
  have hs : HasDerivAt (fun s => valueAt (v (U s) (A s) (J s)) (ψ s x) -
      valueAt (v (U' s) (A' s) (J' s)) (φ s x)) (valueAt (shift T W M N) x) 0 := by
    apply hasDerivAt_pi.mpr
    intro i
    have hv := (q.spatial_rate h hq x i).fun_sub (p.spatial_rate h hp x i)
    have he : dv T W W' M N i + adv (v T W M) (v T W N i) -
        (dv T W W' N M i + adv (v T W N) (v T W M i)) = shift T W M N i := by
      rw [shift,← spatial h W W']
      abel
    rw [← map_sub,he] at hv
    exact hv
  exact ht.prodMk hs

/-- Explicit curves with the required first jets at every admissible graph. -/
def second (T W W' M N : R) (x : Point) (s : ℝ) :=
  readVector (marked (deformHeight T W M s) (deformScale T W W' M s)
      (deformLapse T W M N s)) (trail (v T W M) s x)

theorem bracket (h : Spacelike T) (W W' M N : R) (x : Point) :
    HasDerivAt (fun s => second T W W' M N x s - second T W W' N M x s)
      (readVector (tangent T (shift T W M N)) x) 0 :=
  commutator h (affine T W W' M N) (affine T W W' N M)
    (trail_tracks _) (trail_tracks _) x

#print axioms tangent_deriv
#print axioms Tangent.embedding
#print axioms commutator
#print axioms bracket
end ADM.Slice.GraphFlux.ProperNormal
