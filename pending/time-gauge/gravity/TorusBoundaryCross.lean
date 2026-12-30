import TorusBoundaryForce

/-! # Extract a nonzero interaction between the two input rays and their sum -/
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

open ScaleTT (waveRay₁ waveRay₂ waveRay₃ waveSites waveSum rayCosine)
open EinsteinVertex (wave₁ wave₂ wave₃ k₁ k₂ k₃ A₁ A₂ A₃)
open TorusModuli (field field_scale field_add field_wave)
open TorusModuli.Mix (detector field_test)
open LatticeReduced (kineticCubic)

variable {n : ℕ} (hn : 0 < n) (hS : waveSites n hn ⊆ S)

def source₁ : TorusModuli.Coord S :=
  (0,rayCosine (waveRay₁ n hn) (ScaleTT.wave_mem₁ hn hS) A₁)
def source₂ : TorusModuli.Coord S :=
  (0,rayCosine (waveRay₂ n hn) (ScaleTT.wave_mem₂ hn hS) A₂)
def sensor : TorusModuli.Coord S := TorusModuli.Mix.test hn hS

theorem source₁_field : field (source₁ hn hS) = wave₁ n := by
  rw [source₁,field_wave,ScaleTT.field_rayCosine _ _ (EinsteinVertex.tt₁ n)]; rfl

theorem source₂_field : field (source₂ hn hS) = wave₂ n := by
  rw [source₂,field_wave,ScaleTT.field_rayCosine _ _ (EinsteinVertex.tt₂ n)]; rfl

theorem evaluate (u : Atlas s c) (x y : ℝ) :
    let p := x • source₁ hn hS + y • source₂ hn hS
    third u.hw (s,0,0) (fromP p) (fromP p) (fromQ (sensor hn hS)) =
      2 * (Real.exp (-(3*s)) * -(x*y)) := by
  intro p
  have he := ScaleTT.kinetic_waveSum hn 0 0 1 x y 0
  simp only [waveSum,zero_smul,zero_add,add_zero,one_smul,zero_mul,one_mul,mul_zero] at he
  dsimp only [p]
  rw [mixed,field_add,field_scale,field_scale,source₁_field,source₂_field,sensor,
    field_test,detector,he]

#print axioms evaluate

end ADM.Quantum.TorusAtlas.Clip.Boundary
