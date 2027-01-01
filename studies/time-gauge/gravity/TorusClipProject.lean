import TorusClipLabels

/-! # Projection agrees exactly with finite saturation in physical units -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width)

open LatticeCharge (idx)
open TorusModuli (Input)
open TorusQuantum (action decode orbit)
open AntiWick.Infinite (embed)

variable {S : Finset Site}

def normalize (i : Site) (v : Plane) : Plane := fun k => v k / envelope (idx i 0)

def compress (a : ℝ) (i : Site) (v : Plane) : Plane :=
  factor (sqLength (normalize i v)/a^2) • v

def localCoord (a : ℝ) (x : TorusModuli.Coord S) : TorusModuli.Coord S :=
  (fun i => single a (x.1 i),fun i => compress a i.val (x.2 i))

def restrict (a : ℝ) (e : Input S) : Input S :=
  (e.1,localCoord a e.2.1,localCoord a e.2.2)

theorem denormalize (a : ℝ) (i : Site) (v : Plane) (k : Fin 2) :
    envelope (idx i k) * pair a (normalize i v) k = compress a i v k := by
  have he : envelope (idx i k) = envelope (idx i 0) := rfl
  rw [he,pair,radial,compress,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  exact congrArg (_ * ·) (mul_div_cancel₀ _ (LatticeAtlas.envelope_pos _).ne')

theorem projection (ha : 0 < a) (S : Finset Site) (r : ℝ) (z : Labels) :
    project S (data b ρ ha b.unit r z) = restrict a (decode b ρ S (r,z ∘ embed S)) := by
  refine Prod.ext rfl (Prod.ext (Prod.ext rfl ?_) (Prod.ext rfl ?_))
  · funext i k
    exact denormalize a i.val ((decode b ρ S (r,z ∘ embed S)).2.1.2 i) k
  · funext i k
    exact denormalize a i.val ((decode b ρ S (r,z ∘ embed S)).2.2.2 i) k

#print axioms denormalize
#print axioms projection

end ADM.Quantum.TorusAtlas.Clip
