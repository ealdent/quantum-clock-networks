import SplitLimitGrid
import SplitLimitJets
import SplitLimitModel

/-! Realization on the lattice, on its smooth lift, and in the continuum. -/

noncomputable section
namespace ADM.SplitLimit
open Filter Set TorusSpace
open scoped Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
set_option maxRecDepth 3200

def shift (n : ℕ) (k : Offset) : Module.End ℝ (Site n → ℝ) where
  toFun f s := f (s + rot n k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def gridDiff (n : ℕ) (i : Axis) (r : Radius) : Module.End ℝ (Site n → ℝ) :=
  (2 * r.h n)⁻¹ • (shift n (arm i r n) - shift n (-(arm i r n)))

def gridCoeff (n : ℕ) : R →ₐ[ℝ] (Site n → ℝ) where
  toFun := sample n
  map_zero' := funext fun _ => map_zero (eval _)
  map_add' _ _ := funext fun _ => map_add (eval _) _ _
  map_one' := funext fun _ => map_one (eval _)
  map_mul' _ _ := funext fun _ => map_mul (eval _) _ _
  commutes' c := funext fun _ => (eval _).commutes c

def gridModel (n : ℕ) : Model (Site n → ℝ) where
  coeff := gridCoeff n
  act o := match o with
    | .move u => shift n (u.steps n)
    | .diff i r b => if b then -gridDiff n i r else gridDiff n i r
  trace := mean n

def torusModel : Model R where
  coeff := AlgHom.id ℝ R
  act o := match o with
    | .move _ => LinearMap.id
    | .diff i _ b => if b then -(chart.d i).toLinearMap else (chart.d i).toLinearMap
  trace := avg

def translation (v : Point) : Module.End ℝ R where
  toFun := translate v
  map_add' := translate_add v
  map_smul' := translate_smul v

def torusDiff (n : ℕ) (i : Axis) (r : Radius) : Module.End ℝ R :=
  (2 * r.h n)⁻¹ •
    (translation (r.h n • axis i) - translation ((-r.h n) • axis i))

def lifted (n : ℕ) : Model R where
  coeff := AlgHom.id ℝ R
  act o := match o with
    | .move u => translation (offset n (u.steps n))
    | .diff i r b => if b then -torusDiff n i r else torusDiff n i r
  trace := avg

theorem mean_shift (n : ℕ) (k : Offset) (f g : Site n → ℝ) :
    mean n (f * shift n k g) = mean n (shift n (-k) f * g) := by
  rw [mean_eq, mean_eq]
  congr 1
  have h := Equiv.sum_comp (Equiv.addRight (rot n k)) (fun s => (shift n (-k) f * g) s)
  simpa only [shift, LinearMap.coe_mk, AddHom.coe_mk, Equiv.coe_addRight, Pi.mul_apply,
    rot_neg, add_neg_cancel_right] using h

theorem mean_gridDiff (n : ℕ) (i : Axis) (r : Radius) (f g : Site n → ℝ) :
    mean n (f * gridDiff n i r g) = -mean n (gridDiff n i r f * g) := by
  simp only [gridDiff, LinearMap.smul_apply, LinearMap.sub_apply, mul_smul_comm,
    smul_mul_assoc, map_smul, mul_sub, sub_mul, map_sub, mean_shift, neg_neg, smul_eq_mul]
  ring

theorem grid_parts (n : ℕ) : (gridModel n).Parts := by
  intro o x y
  cases o with
  | move u => exact mean_shift n (u.steps n) x y
  | diff i r b =>
    cases b <;> simp only [gridModel, Op.adj, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, if_false, if_true, LinearMap.neg_apply, neg_mul, mul_neg,
      map_neg, mean_gridDiff, neg_neg]

theorem torus_parts : torusModel.Parts := by
  intro o x y
  cases o with
  | move _ => rfl
  | diff i r b =>
    have h := stokes i (x*y)
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm y, map_add] at h
    cases b
    · change avg (x * chart.d i y) = avg (-(chart.d i x) * y)
      exact (show avg (x * chart.d i y) = -avg (chart.d i x * y) by linarith).trans
        ((avg.map_neg _).symm.trans (congrArg avg (neg_mul (chart.d i x) y).symm))
    · change avg (x * -(chart.d i y)) = avg (chart.d i x * y)
      exact (congrArg avg (mul_neg x (chart.d i y))).trans
        ((avg.map_neg _).trans (show -avg (x * chart.d i y) = avg (chart.d i x * y) by linarith))

theorem sample_center (n : ℕ) (i : Axis) (r : Radius) (f : R) :
    sample n (center i (r.h n) f) = gridDiff n i r (sample n f) := by
  funext s
  rw [center]
  have hp : translate (r.h n • axis i) f = translate (offset n (arm i r n)) f := by
    rw [offset_arm]
  have hm : translate ((-r.h n) • axis i) f = translate (offset n (-(arm i r n))) f := by
    rw [offset_neg, offset_arm, neg_smul]
  rw [hp, hm]
  change eval (node n s) _ = _
  rw [map_smul, map_sub]
  exact congrArg (fun z : ℝ => (2 * r.h n)⁻¹ • z)
    (congrArg₂ (· - ·) (sample_translate n (arm i r n) f s)
      (sample_translate n (-(arm i r n)) f s))

theorem sample_act (n : ℕ) (o : Op) (f : R) :
    sample n ((lifted n).act o f) = (gridModel n).act o (sample n f) := by
  cases o with
  | move u => exact funext (sample_translate n (u.steps n) f)
  | diff i r b =>
    cases b with
    | false => exact sample_center n i r f
    | true =>
      change sample n (-center i (r.h n) f) = -gridDiff n i r (sample n f)
      rw [← sample_center]
      exact funext fun _ => map_neg (eval _) _

theorem Jets.act {F : ℕ → R} {f : R} (hf : Jets F f) (o : Op) :
    Jets (fun n => (lifted n).act o (F n)) (torusModel.act o f) := by
  cases o with
  | move u => exact hf.translate u.small
  | diff i r b =>
    cases b
    · exact hf.center i r
    · exact (hf.center i r).neg

#print axioms mean_shift
#print axioms mean_gridDiff
#print axioms grid_parts
#print axioms torus_parts
#print axioms sample_center
#print axioms sample_act
#print axioms Jets.act

end ADM.SplitLimit
