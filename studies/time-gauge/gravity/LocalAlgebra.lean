import FieldRegion

/-! Local coefficient fields form a real algebra. The same set of
functions supports spatial differentiation, variations and the
formation of all local integrals used below. -/
noncomputable section
namespace Wheeler.Region
open TorusSpace Density Filter
variable {J : Type} (B : Region J)
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 600000

def algebra : Subalgebra ℝ (B.Config → R) where
  carrier := {g | ∃ f : Density J, (∀ z : B.Config, Valid z.val f) ∧
    ∀ z : B.Config, atField z.val f = g z}
  add_mem' := by
    rintro _ _ ⟨f,h,e⟩ ⟨g,j,r⟩
    exact ⟨plus f g, fun z => ⟨h z,j z⟩, fun z => congrArg₂ (·+·) (e z) (r z)⟩
  mul_mem' := by
    rintro _ _ ⟨f,h,e⟩ ⟨g,j,r⟩
    exact ⟨times f g, fun z => ⟨h z,j z⟩, fun z => congrArg₂ (·*·) (e z) (r z)⟩
  algebraMap_mem' c := ⟨coeff (algebraMap ℝ R c), fun _ => trivial, fun _ => rfl⟩

abbrev Form : Type := ↥B.algebra
def read (z : B.Config) : B.Form →ₐ[ℝ] R := (Pi.evalAlgHom ℝ _ z).comp B.algebra.val

theorem extForm {f g : B.Form} (h : ∀ z, B.read z f = B.read z g) : f = g :=
  Subtype.ext (funext h)

def expr (a : B.Form) := a.property.choose
theorem valid_expr (a : B.Form) (z : B.Config) : Valid z.val (B.expr a) :=
  a.property.choose_spec.1 z
theorem expr_eval (a : B.Form) (z : B.Config) : atField z.val (B.expr a) = B.read z a :=
  a.property.choose_spec.2 z

def realize (f : Density J) (h : ∀ z : B.Config, Valid z.val f) : B.Form :=
  ⟨fun z => atField z.val f, f,h,fun _ => rfl⟩

def constant : R →ₐ[ℝ] B.Form where
  toFun f := B.realize (coeff f) (fun _ => trivial)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def coordinateField (j : J) := B.realize (coord j) (fun _ => trivial)

@[simp] theorem read_coord (z : B.Config) (j : J) : B.read z (B.coordinateField j) = z.val j := rfl
@[simp] theorem read_const (z : B.Config) (f : R) : B.read z (B.constant f) = f := rfl


def invRoot (a : B.Form) (h : ∀ z x, 0 < eval x (B.read z a)) : B.Form :=
  B.realize (invSqrt (B.expr a)) fun z => ⟨B.valid_expr a z, by rw [expr_eval]; exact h z⟩

theorem read_root (a : B.Form) (h : ∀ z x, 0 < eval x (B.read z a)) (z : B.Config) :
    B.read z (B.invRoot a h) = rootInv (B.read z a) := by
  change rootInv (atField z.val (B.expr a)) = _
  rw [expr_eval]

def diff (i : Fin 3) (a : B.Form) : B.Form :=
  B.realize (spatial i (B.expr a)) (B.valid_expr a)

@[simp] theorem read_diff (i : Fin 3) (a : B.Form) (z : B.Config) :
    B.read z (B.diff i a) = chart.d i (B.read z a) := by
  change chart.d i (atField z.val (B.expr a)) = _
  rw [expr_eval]

def X (i : Fin 3) : Derivation ℝ B.Form B.Form where
  toFun := B.diff i
  map_add' a b := B.extForm fun z => by simp
  map_smul' r a := B.extForm fun z => by simp
  map_one_eq_zero' := B.extForm fun z => by simp
  leibniz' a b := B.extForm fun z => by simp [Derivation.leibniz]

def space : Electric.Chart (Fin 3) B.Form where
  d := B.X
  commute i j a := B.extForm fun z => by
    change B.read z (B.diff i (B.diff j a)) = B.read z (B.diff j (B.diff i a))
    simp only [read_diff, chart.commute i j]

@[simp] theorem read_space (i : Fin 3) (a : B.Form) (z : B.Config) :
    B.read z (B.space.d i a) = chart.d i (B.read z a) := B.read_diff i a z


def velocity (z : B.Config) (a : B.Form) : Fields J →ₗ[ℝ] R :=
  (tangent z.val (B.expr a)).comp (project B.flip)

theorem velocity_local (z : B.Config) (a : B.Form) (s : R) :
    Contact.Local (Contact.fieldMult J s) (Contact.mult s) (B.velocity z a) :=
  (tangent_local _ _ _).comp (project_local _ _)

theorem jet (z : B.Config) (a : B.Form) (v : Fields J) :
    JetVariation (fun t => B.read (B.move z v t) a) (B.velocity z a v) := by
  have hv := variation (B.coordinate z v) (fun t => B.valid_expr a (B.move z v t))
  simp only [B.start, B.expr_eval] at hv
  rwa [velocity, LinearMap.comp_apply, tangent_eq]

theorem unique (z : B.Config) (a : B.Form) (v : Fields J) {r : R}
    (h : JetVariation (fun t => B.read (B.move z v t) a) r) :
    B.velocity z a v = r := eval_ext fun x =>
  ((B.jet z a v).base.pointwise x).unique (h.base.pointwise x)

variable {B} {z : B.Config} {a b : B.Form} {v : Fields J}

theorem jet_at {r : R} (h : JetVariation (fun t => B.read (B.move z v t) a) r) :
    B.velocity z a v = r := B.unique z a v h

variable (B z a b v)

@[simp] theorem velocity_add :
    B.velocity z (a+b) v = B.velocity z a v + B.velocity z b v := by
  apply B.unique
  simp only [map_add]
  exact (B.jet z a v).add (B.jet z b v)

@[simp] theorem velocity_mul :
    B.velocity z (a*b) v =
      B.velocity z a v * B.read z b + B.read z a * B.velocity z b v := by
  apply B.unique
  have h := (B.jet z a v).mul (B.jet z b v)
  simpa only [map_mul, B.start] using h

@[simp] theorem velocity_space (i : Fin 3) :
    B.velocity z (B.space.d i a) v = chart.d i (B.velocity z a v) := by
  apply B.unique
  simp only [read_space]
  exact (B.jet z a v).d i

@[simp] theorem velocity_coord (j : J) : B.velocity z (B.coordinateField j) v = project B.flip v j :=
  B.unique _ _ _ (B.coordinate z v j)

@[simp] theorem velocity_const (r : R) : B.velocity z (B.constant r) v = 0 :=
  B.unique _ _ _ (JetVariation.const r)

theorem velocity_root (h : ∀ y x, 0 < eval x (B.read y a)) :
    B.velocity z (B.invRoot a h) v =
    ((-1/2:ℝ) • ((B.read z (B.invRoot a h))^3)) * B.velocity z a v := by
  apply B.unique
  have e := (B.jet z a v).invSqrt (G := fun t => B.read (B.move z v t) (B.invRoot a h))
    (h _) (Eventually.of_forall fun t x => by dsimp only; rw [B.read_root]; exact root_eval (h _) x)
  simpa only [start] using e

#print axioms read_space
#print axioms velocity_local
#print axioms jet
#print axioms velocity_mul
#print axioms velocity_root
end Wheeler.Region
