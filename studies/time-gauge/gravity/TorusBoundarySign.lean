import TorusBoundaryEndpoint

/-! # The sign survives all spectators and every scale in the chart -/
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

open AntiWick.Infinite.Signal (band)
variable {i j k : Site} {σ : ℝ}

theorem cube_ext {F G : ℝ → ℝ → ℝ → ℝ}
    (h : ∀ x y z, x^2 = 1 → y^2 = 1 → z^2 = 1 → F x y z = G x y z) :
    cube F = cube G := by
  have hp : (1:ℝ)^2 = 1 := one_pow _
  have hn : (-1:ℝ)^2 = 1 := by norm_num
  simp only [cube,square]
  rw [h 1 1 1 hp hp hp,h (-1) 1 1 hn hp hp,h 1 (-1) 1 hp hn hp,h (-1) (-1) 1 hn hn hp,
    h 1 1 (-1) hp hp hn,h (-1) 1 (-1) hn hp hn,h 1 (-1) (-1) hp hn hn,h (-1) (-1) (-1) hn hn hn]

theorem band_sq {x : ℝ} (h : x^2 = 1) : band x := by
  apply abs_le.mpr
  constructor <;> nlinarith

theorem cube_signed (hs : Signed u a i j k σ) {w r : ℝ} (hr : |r-s| ≤ a) (hw : band w) :
    0 < σ * cube (fun x y z => u.H (endpoint hs.window.pos i j k w r x y z)) := by
  let ha := hs.window.pos
  let b := weaken (endpoint ha i j k w r 0 0 0)
  let X := (a/2) • weaken (pm i)
  let Y := (a/2) • weaken (pm j)
  let Z := (a/2) • weaken (qm k)
  have hem (x y z : ℝ) (hx : band x) (hy : band y) (hz : band z) :
      affine b X Y Z x y z ∈ domain s a := by
    rw [← show weaken (endpoint ha i j k w r x y z) = affine b X Y Z x y z from
      weak_eq ha hs.ij k r hx hy hz hw]
    exact weaken_mem (endpoint_mem ha i j k hr w x y z)
  have he : cube (fun x y z => u.H (endpoint ha i j k w r x y z)) =
      cube (fun x y z => u.hw (affine b X Y Z x y z)) :=
    cube_ext fun _ _ _ hx hy hz => congrArg u.hw
      (weak_eq ha hs.ij k r (band_sq hx) (band_sq hy) (band_sq hz) hw)
  obtain ⟨x,y,z,hx,hy,hz,h⟩ := cube_mean (H:=u.hw) b X Y Z
    fun l m n hl hm hn => (u.analytic_hw (hs.window.inside _
      (hem l m n hl hm hn))).contDiffAt
  rw [he,h]
  let d := affine b X Y Z x y z
  have hp := hs.sign d (hem x y z hx hy hz)
  calc
    _ = (8 * (a/2)^3) * (σ * response u i j k d) := by
      change σ * (8 * third u.hw d X Y Z) = _
      simp only [response,X,Y,Z,map_smul,ContinuousLinearMap.smul_apply,smul_eq_mul]
      ring
    _ > 0 := mul_pos (by have : 0 < a := ha; positivity) hp

#print axioms cube_ext
#print axioms cube_signed

end ADM.Quantum.TorusAtlas.Clip.Boundary
