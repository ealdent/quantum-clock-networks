import SliceEinstein
import TorusStaticEinstein
import TorusMetricUnique
import SliceContinuousGeometryWindow
import SliceContinuousUniform

/-! # A compact interval of exact Einstein histories with varying torus shape -/
noncomputable section
namespace ADM.Slice.ContinuousMeter.EinsteinBand
open Filter Set Quantum
open scoped Topology ContDiff Matrix
open Quantum.TorusAtlas (Atlas Gauge Ball)
open Quantum.TorusAtlas.Clip (Window)
open Quantum.TorusModuli (Hom)
open Quantum.Osgood (staticState)
open Quantum.Osgood.Static (history)
open Quantum.TorusAtlas.Homogeneous (RegularAt path_regular)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3700
set_option maxHeartbeats 1600000

variable {s c a r t : ℝ} {u : Atlas s c} {e : Hom}

abbrev Label (a : ℝ) := ↥(Icc (0 : ℝ) (a/2))

/-- A real shape parameter in the first normalized diagonal mode. -/
def shape (r : ℝ) : Hom := Pi.single 0 r

theorem shape_norm (r : ℝ) : ‖shape r‖ = |r| := by
  simp [shape, Pi.norm_single]

theorem in_band (w : Window u a) (ξ : Label a) : ‖shape ξ‖ < a := by
  rw [shape_norm,abs_of_nonneg ξ.property.1]
  exact lt_of_le_of_lt ξ.property.2 (half_lt_self w.pos)

theorem regular (w : Window u a) (b : Gauge u) (ξ : Label a) :
    ∀ t ∈ Ioo (-a) a, RegularAt b (history s (shape ξ)) t :=
  fun t ht => path_regular b (Osgood.Static.solution w (in_band w ξ).le t ht).1
    (Osgood.Static.smooth _ _).contDiffAt

def frames (w : Window u a) (b : Gauge u) (ξ : Label a) : Frame :=
  Einstein.frame b (history s (shape ξ)) a (regular w b ξ)

theorem einstein (w : Window u a) (b : Gauge u) (ξ : Label a)
    (ht : |t| < a) (x : X) (v l : V) :
    TorusAtlas.Spacetime.Geometry.ricci b (history s (shape ξ)) t x v l =
      3*c^2/16 * (frames w b ξ).g (t,x) v l :=
  Osgood.Static.einstein w (in_band w ξ).le b ht x v l

open TorusSpace Wheeler in
theorem gauge (b : Gauge u) (hd : Ball s u.t (staticState r e)) :
    b.N (staticState r e) = (-4/c:ℝ) • (1:R) ∧ b.shift (staticState r e) = 0 := by
  let d := staticState r e
  have h₁ : TorusMetric.drift d.1 (u.core d) 0 = 0 := by
    funext i j
    simp [TorusMetric.drift,TorusMetric.bend,TorusMetric.normal,ADM.both,pair]
  have h₂ : lie chart (0 : Vec R) (ADM.delta + u.X d) = 0 := by
    funext i j; simp [lie]
  have hr : TorusAtlas.residual u d ((-4/c:ℝ) • (1:R)) 0 = 0 := by
    have hz : u.P d = 0 := Osgood.Static.momentum_zero hd
    rw [TorusAtlas.residual,hz,h₂,add_zero,h₁,add_zero,smul_assoc,one_smul,smul_smul,
      show (-4/c)*(-c/2) = 2 from by have := u.branch; field_simp; ring,sub_self]
  have hf : LatticeAtlas.Free (TorusAtlas.residual u d ((-4/c:ℝ) • (1:R)) 0) := by
    rw [hr]
    simpa only [map_zero] using TorusAtlas.frame_free 0
  obtain ⟨hn,hx⟩ := (b.mean_zero_unique hd _ _ (by simp)).mp hf
  exact ⟨hn.symm,hx.symm⟩

def base : Jet := jet (horizontal 0) 0
def axis (c : ℝ) : V := |(-4/c : ℝ)|⁻¹ • ((1,0) : V)
def direction : Cov := ContinuousLinearMap.proj (R := ℝ) 0

theorem common (w : Window u a) (b : Gauge u) : base ∈ Multi.common (frames w b) :=
  fun ξ => Einstein.jet_mem (regular w b ξ) (abs_lt.mp (by simpa using w.pos : |(0:ℝ)| < a)) 0

theorem normal (w : Window u a) (b : Gauge u) (ξ : Label a) :
    (frames w b ξ).n base = axis c := by
  have ht : (0 : ℝ) ∈ Ioo (-a) a := abs_lt.mp (by simpa using w.pos)
  have h := gauge b (Osgood.Static.solution w (in_band w ξ).le 0 ht).1
  simp only [add_zero] at h
  unfold frames base
  rw [Einstein.normal_eq (regular w b ξ) ht]
  simp [Einstein.lapse,TorusAtlas.Homogeneous.axisTime,history,h.1,h.2,axis]
  exact Or.inr rfl

#print axioms einstein
#print axioms gauge
#print axioms common
#print axioms normal
end ADM.Slice.ContinuousMeter.EinsteinBand
