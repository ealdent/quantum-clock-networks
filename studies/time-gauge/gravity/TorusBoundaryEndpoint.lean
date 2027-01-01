import TorusBoundaryCoordinates

/-! # Fill the whole rectangular solid between eight plateau values -/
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
open Function (update)

def oneAt (k : Site) (z : ℝ) : Site → ℝ := update (fun _ => 1) k z
def threeAt (i j k : Site) (x y w : ℝ) : Site → ℝ :=
  update (update (oneAt k w) j y) i x

def endpoint (ha : 0 < a) (i j k : Site) (w r x y z : ℝ) : State :=
  (r,flat ha (oneAt k z),flat ha (threeAt i j k x y w))

theorem endpoint_mem (ha : 0 < a) (i j k : Site) {r : ℝ} (hr : |r-s| ≤ a) (w x y z : ℝ) :
    endpoint ha i j k w r x y z ∈ domain s a :=
  domain_bound ha hr _ _

theorem boxed_one : boxed (fun _ => 1) := by simp [boxed,band]

theorem flat_three (ha : 0 < a) {i j : Site} (hij : i ≠ j) (k : Site)
    {x y w : ℝ} (hx : band x) (hy : band y) (hw : band w) :
    flat ha (threeAt i j k x y w) = flat ha (threeAt i j k 0 0 w)
      + y • ((a/2) • delta j) + x • ((a/2) • delta i) := by
  have h : boxed (oneAt k w) := boxed_update boxed_one k hw
  have hz : band (0:ℝ) := by simp [band]
  unfold threeAt
  rw [change_flat ha (boxed_update h j hy) i hx,
    Function.update_comm (β:=fun _ : Site => ℝ) hij.symm y 0,Function.update_comm (β:=fun _ : Site => ℝ) hij.symm 0 0,
    change_flat ha (boxed_update h i hz) j hy]

theorem endpoint_eq (ha : 0 < a) {i j : Site} (hij : i ≠ j) (k : Site)
    (r : ℝ) {x y z w : ℝ} (hx : band x) (hy : band y) (hz : band z) (hw : band w) :
    endpoint ha i j k w r x y z =
      affine (endpoint ha i j k w r 0 0 0) ((a/2) • pm i) ((a/2) • pm j) ((a/2) • qm k) x y z := by
  simp only [endpoint,affine,pm,qm,Prod.smul_mk,Prod.mk_add_mk,smul_zero,add_zero]
  rw [flat_three ha hij k hx hy hw,oneAt,oneAt,change_flat ha boxed_one k hz]

theorem weak_eq (ha : 0 < a) {i j : Site} (hij : i ≠ j) (k : Site)
    (r : ℝ) {x y z w : ℝ} (hx : band x) (hy : band y) (hz : band z) (hw : band w) :
    weaken (endpoint ha i j k w r x y z) =
      affine (weaken (endpoint ha i j k w r 0 0 0)) ((a/2) • weaken (pm i))
        ((a/2) • weaken (pm j)) ((a/2) • weaken (qm k)) x y z := by
  rw [endpoint_eq ha hij k r hx hy hz hw]
  simp only [affine,map_add,map_smul]

#print axioms endpoint_mem
#print axioms endpoint_eq
#print axioms weak_eq

end ADM.Quantum.TorusAtlas.Clip.Boundary
