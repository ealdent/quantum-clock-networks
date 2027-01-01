import SignatureMatrix
import FluxSectors

/-!
# Off-shell electric bracket on the three-torus

Postcompose the normal vector field with an arbitrary constant real mixing
of its three outputs. Use the unchanged spatial Lie derivative. At the
identity triad the three positive lapse pairs (1, 2 − cos xᵏ) isolate the
three coordinate Hessians at the origin.
-/

noncomputable section
namespace ElectricSignature
open TorusSpace Electric FieldTest

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 550000

abbrev Field := Matrix Index Index R
def atOrigin (G : Field) : Mat := Matrix.of fun i j => eval 0 (G i j)

/-- The opposite sign from Electric.Chart.structure_function, keeping
    the spatial generator and the order of both Hamiltonians fixed. -/
def raise (G : Field) (f g : R) (a : Index) : R :=
  ∑ b, G a b * (f * chart.d b g - g * chart.d b f)

def unit (i : Index) := uniform (axis i)
def base : chart.Triad := (unit 0, unit 1, unit 2)

theorem base_ground : base = ground 1 := by
  have e (i : Index) : axis i = fun a => (1 : Mat) a i := by
    funext a
    simp [Matrix.one_apply, axis, eq_comm]
  rw [base, unit, unit, unit, e, e, e]
  rfl

theorem base_det : chart.det base = 1 := by
  rw [base_ground, ground_det, Matrix.det_one, scalar, map_one]

def probe (k : Index) := 1 + 1 - cs k

theorem probe_positive (k : Index) (x : Point) : 0 < eval x (probe k) := by
  rw [probe, map_sub, map_add, map_one, cs_eval]
  linarith [Real.cos_le_one (x k)]

theorem probe_d (k d : Index) : chart.d d (probe k) = if d = k then sn k else 0 := by
  rw [probe, map_sub, map_add, Derivation.map_one_eq_zero, d_cs]
  split <;> simp

theorem probe_dd (k d j : Index) :
    eval 0 (chart.d d (chart.d j (probe k))) = axis j k * axis d k := by
  rw [probe_d]
  by_cases e : j = k <;> by_cases f : d = k <;> simp [e, f, axis, d_sn]

/-- Real linear action on the internal index only. -/
def row (m : Point) : chart.Triad →ₗ[ℝ] chart.Flux :=
  m 0 • LinearMap.fst ℝ _ _ +
  m 1 • (LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _) +
  m 2 • (LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)

def mix (M : Mat) : chart.Triad →ₗ[ℝ] chart.Triad :=
  (row (M 0)).prod ((row (M 1)).prod (row (M 2)))

def normal (M : Mat) (f : R) : chart.Gen := .lin (mix M) (chart.normal f)

theorem fixed (M : Mat) : (normal M 1).ev base = 0 := by
  rw [normal, Expr.ev_lin, base_ground, ground_frozen, map_zero]

def bracket (M : Mat) (f g : R) (e : chart.Triad) : chart.Triad :=
  ((normal M g).along (normal M f)).ev e - ((normal M f).along (normal M g)).ev e

theorem bracket_unit (M : Mat) (g : R) :
    bracket M 1 g base = mix M (((normal M g).along (chart.normal 1)).ev base) := by
  have z : ((normal M 1).along (chart.normal g)).ev base = 0 := by
    rw [chart.normal_deriv, fixed]
    simp
  have h : ((normal M 1).along (normal M g)).ev base = 0 := by
    change ((normal M 1).along (.lin (mix M) (chart.normal g))).ev base = (0 : chart.Triad)
    rw [Expr.along_lin, Expr.ev_lin, z, map_zero]
  rw [bracket, h]
  exact sub_zero (mix M (((normal M g).along (chart.normal 1)).ev base))

def pick (i : Index) (e : chart.Triad) : chart.Flux := ![e.1, e.2.1, e.2.2] i
def value (i a : Index) (e : chart.Triad) : ℝ := eval 0 ((pick i e).val a)
def slope (d i a : Index) (e : chart.Triad) : ℝ := eval 0 (chart.d d ((pick i e).val a))

theorem pick_mix (M : Mat) (e : chart.Triad) (i : Index) :
    pick i (mix M e) = M i 0 • pick 0 e + M i 1 • pick 1 e + M i 2 • pick 2 e := by
  fin_cases i <;> rfl

theorem value_mix (M : Mat) (e : chart.Triad) (i a : Index) :
    value i a (mix M e) =
      M i 0 * value 0 a e + M i 1 * value 1 a e + M i 2 * value 2 a e := by
  simp only [value, pick_mix, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
    Pi.smul_apply, map_add, map_smul, smul_eq_mul]

theorem slope_mix (M : Mat) (e : chart.Triad) (d i a : Index) :
    slope d i a (mix M e) =
      M i 0 * slope d 0 a e + M i 1 * slope d 1 a e + M i 2 * slope d 2 a e := by
  simp only [slope, pick_mix, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
    Pi.smul_apply, map_add, Derivation.map_smul, map_smul, smul_eq_mul]

theorem unit_dir (i : Index) (f : R) : chart.dir (unit i).val f = chart.d i f := by
  simp [Chart.dir, unit, uniform, axis, scalar, apply_ite]

theorem unit_const (j i a : Index) : chart.d j ((unit i).val a) = 0 := d_scalar _ _

theorem unit_eval (i a : Index) : eval 0 ((unit i).val a) = axis i a := rfl

theorem twist_left (i : Index) (E : chart.Flux) (a : Index) :
    (chart.twist 1 (unit i) E).val a = chart.d i (E.val a) := by
  rw [chart.twist_apply]
  simp only [Chart.br, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, unit_dir,
    Derivation.map_one_eq_zero, one_mul, zero_mul, add_zero]
  simp [Chart.dir, unit_const]

theorem twist_right (i : Index) (E : chart.Flux) (a : Index) :
    (chart.twist 1 E (unit i)).val a = - chart.d i (E.val a) := by
  rw [chart.twist_skew, Submodule.coe_neg, Pi.neg_apply, twist_left]

theorem normal_at_base (f : R) (i a : Index) :
    (pick i ((chart.normal f).ev base)).val a =
      chart.d (next i) f * (unit (prev i)).val a -
        chart.d (prev i) f * (unit (next i)).val a := by
  have u (j l : Index) : (chart.twist f (unit j) (unit l)).val a =
      chart.d j f * (unit l).val a - chart.d l f * (unit j).val a := by
    rw [chart.twist_apply]
    simp [Chart.br, unit_dir, unit_const]
  rw [chart.normal_ev]
  fin_cases i <;> exact u _ _

theorem slope_probe (k d i a : Index) :
    slope d i a ((chart.normal (probe k)).ev base) =
      axis d k * (axis (next i) k * axis (prev i) a - axis (prev i) k * axis (next i) a) := by
  rw [slope, normal_at_base, map_sub, Derivation.leibniz, Derivation.leibniz,
    unit_const, unit_const]
  simp only [smul_eq_mul, mul_zero, zero_add, map_sub, map_mul, unit_eval, probe_dd]
  ring

theorem linearized (P : chart.Gen) (i a : Index) :
    value i a ((P.along (chart.normal 1)).ev base) =
      slope (next i) (prev i) a (P.ev base) - slope (prev i) (next i) a (P.ev base) := by
  rw [chart.normal_deriv]
  fin_cases i <;>
    simp [value, slope, base, pick, next, prev, twist_left, twist_right, sub_eq_add_neg, add_comm]

theorem raised_probe (G : Field) (k a : Index) :
    raise G 1 (probe k) a = G a k * sn k := by
  simp [raise, Derivation.map_one_eq_zero, probe_d, mul_ite]

theorem raised_slope (G : Field) (k i a : Index) :
    eval 0 (chart.d i (raise G 1 (probe k) a)) = atOrigin G a k * axis i k := by
  rw [raised_probe, Derivation.leibniz, d_sn]
  by_cases e : i = k <;> simp [smul_eq_mul, atOrigin, axis, e]

theorem spatial_entry (G : Field) (k i a : Index) :
    value i a ((chart.spatial (raise G 1 (probe k))).ev base) =
    atOrigin G k k * axis i a - atOrigin G a k * axis i k := by
  let X := raise G 1 (probe k)
  have p : pick i ((chart.spatial X).ev base) = chart.move X (unit i) := by
    rw [chart.spatial_ev]
    fin_cases i <;> rfl
  have r : eval 0 (chart.div X) = atOrigin G k k := by
    simp [Chart.div, X, raised_slope, axis, mul_ite]
  have z : chart.dir X ((unit i).val a) = 0 := by simp [Chart.dir, unit_const]
  rw [value, p]
  change eval 0 (chart.drag X (unit i).val a) = _
  rw [Chart.drag, Pi.add_apply, Chart.br, z, unit_dir, Pi.smul_apply,
    smul_eq_mul, map_add, map_sub, map_zero, map_mul, r, unit_eval]
  rw [show X = raise G 1 (probe k) from rfl, raised_slope]
  ring

#print axioms base_det
#print axioms probe_positive
#print axioms slope_probe
#print axioms linearized
#print axioms spatial_entry
end ElectricSignature
