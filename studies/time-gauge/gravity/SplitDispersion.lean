import SplitDispersionCoeff
import SplitDispersionField

/-! # The axial quadratic symbol of the actual finite uniform ADM normal -/
noncomputable section
namespace ADM.Split.Dispersion
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat FlatPair
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000
variable {n : ℕ}

variable (u v : Cell n → ℝ)

/-- The site density after factoring out the square of the line parameter. -/
def density (J : Cell n → ℝ) (t : ℝ) (x : Cell n) : ℝ :=
  (detQ (t * u x))^2 * (v x ^ 2 / 2 - 2 * u x * J x) -
    detQ (t * u x) * (3 / 2 + (t * u x)^2 / 2) *
      difference r1 0 u x * difference r2 0 u x

variable {L : Second} {J : Cell n → ℝ}

theorem siteWith (hu : Axial u) (hJ : SecondAlong L u v J) (x : Cell n) (t : ℝ) :
    read (line (diagStep n) (direction u v) t) x (normalWith L) =
      t^2 * density u v J t x := by
  rw [(line_data u v hu hJ x t).normal_exact,density]
  ring

theorem exactWith (hu : Axial u) (hJ : SecondAlong L u v J) (t : ℝ) :
    (grid n (normalWith L)).eval (line (diagStep n) (direction u v) t) =
      t^2 * mean n (density u v J t) := by
  change _ = t^2 • mean n (density u v J t)
  rw [←map_smul]
  simp only [grid,Block.eval_scale,Block.eval_collect,eval_expand,mean_eq,Pi.smul_apply,smul_eq_mul]
  exact congrArg ((count n)⁻¹ * ·) (sum_congr rfl fun x _ => siteWith u v hu hJ x t)

theorem quadraticWith (hu : Axial u) (hJ : SecondAlong L u v J) :
    (FlatPair.degree (diagStep n) 2 (grid n (normalWith L))).eval (direction u v) =
      mean n (fun x => v x ^ 2 / 2 - 2 * u x * J x -
        3 / 2 * difference r1 0 u x * difference r2 0 u x) := by
  have hc : ContinuousAt (fun t => mean n (density u v J t)) 0 := by
    simp only [mean_eq,density,detQ]
    fun_prop
  rw [quadratic_of_line _ _ _ hc (exactWith u v hu hJ)]
  apply congrArg (mean n)
  funext x
  simp [density,detQ]

/-- All grid sizes, arbitrary axial metric profile, and unrestricted momentum profile. -/
theorem quadratic (hu : Axial u) :
    (FlatPair.degree (diagStep n) 2 (grid n (normal 1))).eval (direction u v) =
      mean n (fun x => v x ^ 2 / 2 - 2 * u x * difference r1 0 (difference r1 0 u) x -
        3 / 2 * difference r1 0 u x * difference r2 0 u x) :=
  quadraticWith u v hu (secondAlong_ddq u v hu)

#print axioms density
#print axioms siteWith
#print axioms exactWith
#print axioms quadraticWith
#print axioms quadratic
end ADM.Split.Dispersion
