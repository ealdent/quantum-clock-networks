import LocalAlgebra
import DistinctPoints

/-!
# Variational derivatives and Hessians of integrated densities

Construct momenta as local coefficient fields, with all spatial
derivatives on the test variation removed by Stokes. The Hessian
is symmetric as an actual second variation on the allowed region.
-/
noncomputable section
open TorusSpace Filter
namespace Wheeler.Region
open Density
variable {J : Type} (B : Region J)
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 700000

def atPoint (z : B.Config) (w : J → B.Form) : Fields J := fun j => B.read z (w j)

def symmetrize (w : J → B.Form) (j : J) := (2:ℝ)⁻¹ • (w j + w (B.flip j))

theorem read_symm (z : B.Config) (w : J → B.Form) :
    B.atPoint z (B.symmetrize w) = project B.flip (B.atPoint z w) := by
  funext j
  change B.read z ((2:ℝ)⁻¹ • (w j + w (B.flip j))) = (2:ℝ)⁻¹ •
    (B.read z (w j) + B.read z (w (B.flip j)))
  rw [map_smul, map_add]

def along (w : J → B.Form) (a : B.Form) : B.Form :=
  B.realize (change (fun j => B.expr (B.symmetrize w j)) (B.expr a))
    (fun z => valid_change (B.valid_expr a z) (fun j => B.valid_expr (B.symmetrize w j) z))

theorem read_along (z : B.Config) (w : J → B.Form) (a : B.Form) :
    B.read z (B.along w a) = B.velocity z a (B.atPoint z w) := by
  rw [velocity, LinearMap.comp_apply, tangent_eq, ← B.read_symm]
  exact change_congr z.val (B.expr a) (fun j => B.expr (B.symmetrize w j))
    (fixed (B.atPoint z (B.symmetrize w))) (fun j => B.expr_eval _ _)

def formLine (v : Fields J) : J → B.Form := fun j => B.constant (v j)

theorem read_line (z : B.Config) (v : Fields J) :
    B.atPoint z (B.formLine v) = v := rfl

/-- Variation with a fixed velocity, using the representative only
to compute the derivative. -/
def linearChange (v : Fields J) (a : B.Form) :=
  B.realize (change (fixed (project B.flip v)) (B.expr a))
    (fun z => valid_change (B.valid_expr a z) (fun _ => trivial))

theorem read_change (z : B.Config) (v : Fields J) (a : B.Form) :
    B.read z (B.linearChange v a) = B.velocity z a v := by
  rw [velocity, LinearMap.comp_apply, tangent_eq]
  rfl

theorem second_change (z : B.Config) (v w : Fields J) (a : B.Form) :
    B.velocity z (B.linearChange w a) v =
    atField z.val (change (fixed (project B.flip v))
      (change (fixed (project B.flip w)) (B.expr a))) := by
  apply B.unique
  have h := variation (B.coordinate z v) (fun t =>
    valid_change (B.valid_expr a (B.move z v t)) (h := fixed (project B.flip w))
      (fun _ => trivial))
  rw [start] at h
  exact h

theorem second_symm (z : B.Config) (v w : Fields J) (a : B.Form) :
    B.velocity z (B.linearChange w a) v = B.velocity z (B.linearChange v a) w := by
  rw [second_change, second_change]
  exact Density.commute _ _ _ _

variable [Fintype J] [DecidableEq J]

def unprojected (a : B.Form) (j : J) : B.Form :=
  B.realize (adj (B.expr a) (coeff 1) j) fun z =>
    valid_adj (B.valid_expr a z) (w := coeff 1) trivial j

def momenta (a : B.Form) := B.symmetrize (B.unprojected a)
def mom (z : B.Config) (a : B.Form) := B.atPoint z (B.momenta a)

omit [Fintype J] in
theorem mom_symm (z : B.Config) (a : B.Form) (j : J) :
    B.mom z a (B.flip j) = B.mom z a j := by
  rw [mom, momenta, read_symm, reflected]

theorem euler (z : B.Config) (a : B.Form) (v : Fields J) :
    avg (B.velocity z a v) = pairing (B.mom z a) v := by
  rw [mom, momenta, read_symm, pairing_project, velocity, LinearMap.comp_apply, tangent_eq]
  have h := adjoint z.val (project B.flip v) (B.expr a) (coeff 1)
  rw [atField, one_mul] at h
  exact h

theorem first_var (z : B.Config) (a : B.Form) (v : Fields J) :
    HasDerivAt (fun t => avg (B.read (B.move z v t) a)) (pairing (B.mom z a) v) 0 := by
  rw [← euler]
  exact (B.jet z a v).base.average

def fieldD (z : B.Config) (w : J → B.Form) : Module.End ℝ (Fields J) :=
  LinearMap.pi (fun j => B.velocity z (w j))

def hess (z : B.Config) (a : B.Form) := B.fieldD z (B.momenta a)

theorem hess_local (z : B.Config) (a : B.Form) (s : R) :
    Contact.Local (Contact.fieldMult J s) (Contact.fieldMult J s) (B.hess z a) :=
  Contact.Local.of_components (fun j => B.velocity_local z (B.momenta a j) s)

omit [DecidableEq J] in
theorem field_pair_deriv (z : B.Config) (p r : J → B.Form) (v : Fields J) :
    HasDerivAt (fun t => pairing (B.atPoint (B.move z v t) p) (B.atPoint (B.move z v t) r))
      (pairing (B.fieldD z p v) (B.atPoint z r) + pairing (B.atPoint z p) (B.fieldD z r v)) 0 := by
  simp only [pairing_def, ← Finset.sum_add_distrib, ← map_add]
  apply HasDerivAt.fun_sum
  intro j _
  have hp := (B.jet z (p j) v).mul (B.jet z (r j) v)
  simp only [B.start] at hp
  exact hp.base.average

theorem second_var (z : B.Config) (a : B.Form) (v w : Fields J) :
    HasDerivAt (fun t => pairing (B.mom (B.move z v t) a) w)
      (pairing (B.hess z a v) w) 0 := by
  have h := B.field_pair_deriv z (B.momenta a) (B.formLine w) v
  have h0 : B.fieldD z (B.formLine w) v = 0 := by
    funext j
    exact B.velocity_const z v (w j)
  rw [h0, map_zero, add_zero] at h
  exact h

theorem symmetric (z : B.Config) (a : B.Form) (v w : Fields J) :
    pairing (B.hess z a v) w = pairing (B.hess z a w) v := by
  have h (v w : Fields J) :
      pairing (B.hess z a v) w = avg (B.velocity z (B.linearChange w a) v) := by
    have hp := (B.jet z (B.linearChange w a) v).base.average
    simp_rw [read_change, euler] at hp
    rw [euler]
    exact (B.second_var z a v w).unique hp
  rw [h, h w v, second_symm]

def calculus : Calculus B.Config B.Form (Fields J) (Fields J) where
  pair := pairing
  separates := pairing_separates
  vary := B.move
  start := B.start
  value z a := avg (B.read z a)
  momentum := B.mom
  hessian := B.hess
  dval z v a := B.first_var z a v
  dmom z v a w := B.second_var z a v w
  symm := B.symmetric

def locality : B.calculus.Locality where
  u := Contact.fieldMult J (sn 0)
  v := Contact.fieldMult J (sn 0)
  nodiscrete := Contact.noModes_fields J
  local_atom z a := B.hess_local z a _

#print axioms second_symm
#print axioms euler
#print axioms first_var
#print axioms second_var
#print axioms symmetric
#print axioms hess_local
#print axioms locality
end Wheeler.Region
