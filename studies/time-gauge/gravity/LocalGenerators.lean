import FunctionalMomentum
import MetricOperators

/-!
# Generators from local densities

A vector of local densities determines a shift. A symmetric local
kernel and a potential density determine a normal generator. Every
contraction stays in the density algebra. Its integrated first
variation is computed by differentiating the pairing of the fields.
-/

noncomputable section
open TorusSpace
namespace Wheeler.Region
variable {J : Type} [Fintype J] (B : Region J)
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 700000

/-- Contract the coefficients before spatial integration. -/
def localPair (p r : J → B.Form) : B.Form := ∑ j, p j * r j

theorem avg_localPair (z : B.Config) (p r : J → B.Form) :
    avg (B.read z (B.localPair p r)) = pairing (B.atPoint z p) (B.atPoint z r) := by
  simp only [localPair, map_sum, map_mul, pairing_def, atPoint]

/-- The symbol takes local covectors back to local fields. Its change
is separated from the variation of the input. -/
structure Kernel (B : Region J) where
  act : (J → B.Form) → (J → B.Form)
  A : B.Config → Module.End ℝ (Fields J)
  dA : B.Config → Fields J → Fields J → Fields J
  sym : ∀ z p r, pairing p (A z r) = pairing r (A z p)
  read : ∀ z p, B.atPoint z (act p) = A z (B.atPoint z p)
  diff : ∀ z p v, B.fieldD z (act p) v = dA z v (B.atPoint z p) + A z (B.fieldD z p v)

variable [DecidableEq J]

theorem mom_localPair (z : B.Config) (p r : J → B.Form) (v : Fields J) :
    pairing (B.mom z (B.localPair p r)) v =
      pairing (B.fieldD z p v) (B.atPoint z r) + pairing (B.atPoint z p) (B.fieldD z r v) := by
  rw [← B.euler]
  have h := (B.jet z (B.localPair p r) v).base.average
  simp_rw [B.avg_localPair] at h
  exact h.unique (B.field_pair_deriv z p r v)

/-- The field-dependent vector is differentiated along with the
momentum in the local density. -/
def shift (w : J → B.Form) : B.calculus.Shift where
  S a := B.localPair (B.momenta a) w
  X z := B.atPoint z w
  dX z := B.fieldD z w
  value z a := B.avg_localPair z (B.momenta a) w
  diff z v a := B.mom_localPair z (B.momenta a) w v

/-- The symbol acts on the second momentum. Symmetry identifies the
term containing its Hessian after differentiating the pairing. -/
def normal (kernel : B.Kernel) (U : B.Form) : B.calculus.Normal where
  U := U
  N a b := B.localPair (B.momenta a) (kernel.act (B.momenta b))
  A := kernel.A
  sym z := {
    symm := kernel.sym z
    on_atom := by
      intro a b
      change avg (B.read z (B.localPair (B.momenta a) (kernel.act (B.momenta b)))) = _
      rw [B.avg_localPair, kernel.read]
      rfl }
  dA z v p r := pairing p (kernel.dA z v r)
  diff := by
    intro z v a b
    change pairing (B.mom z (B.localPair (B.momenta a) (kernel.act (B.momenta b)))) v =
      pairing (B.mom z a) (kernel.dA z v (B.mom z b)) +
      pairing (B.hess z a v) (kernel.A z (B.mom z b)) +
      pairing (B.hess z b v) (kernel.A z (B.mom z a))
    rw [B.mom_localPair, kernel.read, kernel.diff, map_add,
      kernel.sym z _ (B.fieldD z (B.momenta b) v)]
    unfold hess mom
    ring

variable (w : J → B.Form) (k : B.Kernel) (U : B.Form) (z : B.Config)

@[simp] theorem shift_S (a : B.Form) :
    (B.shift w).S a = B.localPair (B.momenta a) w := rfl
@[simp] theorem shift_X : (B.shift w).X z = B.atPoint z w := rfl
@[simp] theorem shift_dX (v : Fields J) : (B.shift w).dX z v = B.fieldD z w v := rfl

@[simp] theorem normal_U : (B.normal k U).U = U := rfl
@[simp] theorem normal_N (a b : B.Form) :
    (B.normal k U).N a b = B.localPair (B.momenta a) (k.act (B.momenta b)) := rfl
@[simp] theorem normal_A : (B.normal k U).A z = k.A z := rfl
@[simp] theorem normal_dA (v p r : Fields J) :
    (B.normal k U).dA z v p r = pairing p (k.dA z v r) := rfl

/-- A real polynomial viewed as a complex wave with zero imaginary part. -/
def realWave (p : Poly B.Form) : Domain.Wave B.calculus.value :=
  Domain.wave _ p (.lit 0)

theorem D_value (p : Poly B.Form) :
    (Calculus.D (B.shift w) (B.realWave p)).val z =
      -Complex.I * Poly.ev (B.calculus.value z) (Poly.delta (B.shift w).S p) := by
  rw [realWave, Calculus.D_wave]
  change -Complex.I * Domain.amp _ _ _ z = _
  simp only [Domain.amp, Poly.ev_delta_lit, Complex.ofReal_zero, mul_zero, add_zero]

theorem H_value (p : Poly B.Form) :
    (Calculus.H B.locality (B.normal k U) (B.realWave p)).val z =
      ((-Poly.ev (B.calculus.value z) (Poly.kin (B.normal k U).N p) +
        avg (B.read z U) * Poly.ev (B.calculus.value z) p : ℝ) : ℂ) := by
  rw [realWave, Calculus.H_wave]
  change Domain.amp _ _ _ z = _
  simp only [Domain.amp, Poly.H, Poly.ev_add, Poly.ev_mul, Poly.ev_atom, Poly.ev_lit,
    Poly.ev_kin_lit, mul_zero, add_zero, Complex.ofReal_zero, neg_one_mul, normal_U]
  rfl

theorem D_lit (c : ℝ) :
    (Calculus.D (B.shift w) (B.realWave (.lit c))).val z = 0 := by
  rw [D_value]
  simp

theorem D_atom (a : B.Form) :
    (Calculus.D (B.shift w) (B.realWave (.atom a))).val z =
      -Complex.I * pairing (B.mom z a) (B.atPoint z w) := by
  rw [D_value, Poly.ev_delta_atom, (B.shift w).value]
  rfl

theorem H_lit (c : ℝ) :
    (Calculus.H B.locality (B.normal k U) (B.realWave (.lit c))).val z =
      ((avg (B.read z U) * c : ℝ) : ℂ) := by
  rw [H_value, Poly.ev_kin_lit, neg_zero, zero_add, Poly.ev_lit]

theorem H_atom (a : B.Form) :
    (Calculus.H B.locality (B.normal k U) (B.realWave (.atom a))).val z =
      ((avg (B.read z U) * avg (B.read z a) : ℝ) : ℂ) := by
  rw [H_value, Poly.ev_kin_atom, neg_zero, zero_add]
  rfl

/-- The first test in which the kinetic operator contributes. -/
theorem H_two (a b : B.Form) :
    (Calculus.H B.locality (B.normal k U)
      (B.realWave (.mul (.atom a) (.atom b)))).val z =
      ((-(2 * pairing (B.mom z a) (k.A z (B.mom z b))) +
        avg (B.read z U) * (avg (B.read z a) * avg (B.read z b)) : ℝ) : ℂ) := by
  rw [H_value, Poly.ev_kin_mul, Poly.ev_kin_atom, Poly.ev_kin_atom, zero_mul, mul_zero,
    zero_add, zero_add, Poly.ev_gamma_atom_atom, ((B.normal k U).sym z).on_atom]
  rfl

theorem H_square (a : B.Form) :
    (Calculus.H B.locality (B.normal k U)
      (B.realWave (.mul (.atom a) (.atom a)))).val z =
      ((-(2 * pairing (B.mom z a) (k.A z (B.mom z a))) +
        avg (B.read z U) * (avg (B.read z a))^2 : ℝ) : ℂ) := by
  rw [H_two, sq]

/-- A linear probe with arbitrary fixed coefficients. It realizes
every covector compatible with the index symmetry. -/
def linearProbe (p : Fields J) : B.Form := B.localPair (B.formLine p) B.coordinateField

theorem mom_linearProbe (p : Fields J) :
    B.mom z (B.linearProbe p) = project B.flip p := by
  have hc (v : Fields J) : B.fieldD z (B.formLine p) v = 0 := by
    funext j
    exact B.velocity_const z v (p j)
  have hx (v : Fields J) : B.fieldD z B.coordinateField v = project B.flip v := by
    funext j
    exact B.velocity_coord z v j
  apply sub_eq_zero.mp
  apply pairing_separates
  intro v
  rw [map_sub, LinearMap.sub_apply, linearProbe, mom_localPair, hc, hx, read_line,
    map_zero, LinearMap.zero_apply, zero_add, pairing_project, sub_self]

theorem momentum_range (p : Fields J) :
    (∃ a : B.Form, B.mom z a = p) ↔ ∀ j, p (B.flip j) = p j := by
  constructor
  · rintro ⟨a, rfl⟩
    exact B.mom_symm z a
  · intro e
    exact ⟨B.linearProbe p, (B.mom_linearProbe z p).trans (B.projected e)⟩

/-- Nonzero projected velocities are detected by a single local integral. -/
theorem D_ne_zero (hw : project B.flip (B.atPoint z w) ≠ 0) :
    Calculus.D (B.shift w) ≠ 0 := by
  intro he
  apply hw
  apply pairing_separates
  intro p
  have h := B.D_atom w z (B.linearProbe p)
  rw [he, LinearMap.zero_apply, mom_linearProbe, pairing_project] at h
  change (0 : ℂ) = _ at h
  have e := Complex.ofReal_eq_zero.mp
    ((mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero))
  simpa only [pairing_def, mul_comm] using e

/-- A kinetic entry visible on the projected fields forces a nonzero
Hamiltonian for every potential. The constant wave isolates the potential. -/
theorem H_ne_zero (p r : Fields J)
    (hk : pairing (project B.flip p) (k.A z (project B.flip r)) ≠ 0) :
    Calculus.H B.locality (B.normal k U) ≠ 0 := by
  intro he
  have h₀ := B.H_lit k U z 1
  rw [he, LinearMap.zero_apply, mul_one] at h₀
  change (0 : ℂ) = _ at h₀
  have hu := Complex.ofReal_eq_zero.mp h₀.symm
  have h := B.H_two k U z (B.linearProbe p) (B.linearProbe r)
  rw [he, LinearMap.zero_apply, mom_linearProbe, mom_linearProbe, hu, zero_mul, add_zero] at h
  change (0 : ℂ) = _ at h
  exact hk ((mul_eq_zero.mp (neg_eq_zero.mp (Complex.ofReal_eq_zero.mp h.symm))).resolve_left
    (by norm_num))

#print axioms avg_localPair
#print axioms mom_localPair
#print axioms shift
#print axioms normal
#print axioms D_lit
#print axioms D_atom
#print axioms H_lit
#print axioms H_atom
#print axioms H_two
#print axioms H_square
#print axioms mom_linearProbe
#print axioms momentum_range
#print axioms D_ne_zero
#print axioms H_ne_zero
end Wheeler.Region
