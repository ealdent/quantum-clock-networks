import TensorCubicGenerator

/-! # The graph at the free ground state fixes the linear response of the unitary -/
noncomputable section
namespace ADM.Quantum.HJ.TensorCubic
open Filter Set Flow RadialTT
open scoped Topology
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

open Flow.DeSitter Flow.DeSitter.Torus ADM.Gowdy ADM.Gowdy.Operator.Spectrum
open scoped InnerProductSpace
variable {c k : ℝ}

open TorusSpace LatticeTT EinsteinVertex
open TensorForm (Ray Forward forward_ne)
open LocalHessian (sine phase sine_eval)

namespace Window
open scoped ContDiff
variable {s t : ℝ} {f : ℝ → ℂ}

open Wick
open scoped ComplexConjugate

namespace Drive
variable (h : Drive s t c f) (e : Catalog) (u : ℝ)

def image := Burst.synth e c u (fun g => matrix e s t c f g allUp)

include h in
theorem image_eq :
    Complex.I • image (s:=s) (t:=t) (c:=c) (f:=f) e u = pulse e s t c u f := by
  have b := (Burst.hasSum e c u _ (h.decay_matrix h.ne e).pure).const_smul Complex.I
  have he : (fun g => Complex.I • Burst.term e c u
      (fun q => matrix e s t c f q (true,true,true)) g) = Burst.term e c u (data e s t c f) := by
    funext g
    rw [Burst.term,Burst.term,smul_smul,matrix,h.pure h.ne]
    rfl
  rw [he] at b
  exact b.unique (Burst.hasSum e c u _ (h.summable h.ne e))

theorem ground :
    (Torus.state e c u,image (s:=s) (t:=t) (c:=c) (f:=f) e u) ∈ (h.generator e u).graph :=
  LinearPMap.le_graph_of_le (h.extends_bare e u)
    (Wick.vacuum_graph _ _ _ _ (h.decay_matrix h.ne e))

def unitary (α : ℝ) := (h.extend e u).cayley (α/2)

theorem start (x : fixed e) : h.unitary e u 0 x = x := by
  simp [unitary]

theorem initial {x y : fixed e} (hg : (x,y) ∈ (h.generator e u).graph) :
    HasDerivAt (fun α : ℝ => h.unitary e u α x) (Complex.I • y) 0 := by
  have hd : HasDerivAt (fun α : ℝ => α/2) (1/2) 0 :=
    (hasDerivAt_id' (0:ℝ)).div_const 2
  have he := (h.extend e u).derivative_of_graph hg
  have hh : HasDerivAt (fun α : ℝ => (h.extend e u).cayley α x)
      ((2 * Complex.I) • y) ((fun α : ℝ => α/2) 0) := by simpa using he
  have hg' := hh.scomp 0 hd
  rw [← smul_assoc,Complex.real_smul,show (((1/2:ℝ):ℂ)*(2*Complex.I)) = Complex.I by
    push_cast; ring] at hg'
  exact hg'

theorem reads :
    HasDerivAt (fun α : ℝ => h.unitary e u α (Torus.state e c u)) (pulse e s t c u f) 0 := by
  rw [← h.image_eq e u]
  exact h.initial e u (h.ground e u)

#print axioms ground
#print axioms initial
#print axioms reads

end Drive

end Window

end ADM.Quantum.HJ.TensorCubic
