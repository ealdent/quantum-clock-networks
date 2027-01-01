import SplitResonance
import SplitWide
import GraphZero

/-!
# A separated kinetic pair lies outside the original polynomial domain

When a label from the enlarged calculus agrees with an old polynomial,
differentiate the equality twice. Its graph contact Hessian equals a
diagonal contact plus the old smooth mixed kernel. Uniqueness modulo
the three graphs forces the entire smooth term to vanish. The Hessian
must therefore be local on the ordinary diagonal. The scalar-square
label violates this necessary condition at every genuine separation.
-/

noncomputable section
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 800000

namespace Wheeler.Region
variable {J : Type} [Fintype J] [DecidableEq J] (B : Region J)
  (k : B.Kernel) (e : Point) (a : Poly.Wide B.Form) (F : Poly B.Form)
  (he : ∀ y, (B.wide k e).value y a = B.calculus.val y F) (z : B.Config)

include he in
theorem wide_atom_second : (B.wide k e).hessian z a = B.calculus.secondMap z F := by
  have hm (y : B.Config) : (B.wide k e).momentum y a = B.calculus.grad y F := by
    apply B.calculus.separate
    intro v
    have d := (B.wide k e).dval y v a
    simp_rw [he] at d
    exact d.unique (B.calculus.first y v F)
  apply LinearMap.ext
  intro v
  apply B.calculus.separate
  intro w
  have d := (B.wide k e).dmom z v a w
  simp_rw [hm] at d
  exact d.unique (B.calculus.second z v w F)

private theorem local_diag (s : R) :
    Contact.Local (Contact.fieldMult J s) (Contact.fieldMult J s) (B.calculus.diagonal z F) := by
  induction F with
  | lit => exact Contact.Local.zero _ _
  | atom a => exact B.hess_local z a s
  | add _ _ h j => exact h.add j
  | mul _ _ h j => exact (h.smul _).add (j.smul _)

include he in
theorem wide_atom_local (s : R) :
    Contact.Local (Contact.fieldMult J s) (Contact.fieldMult J s) ((B.wide k e).hessian z a) := by
  have g : GraphContact e ((B.wide k e).hessian z a) := (B.label k a).graph e z
  rw [B.wide_atom_second k e a F he z, Calculus.secondMap] at g ⊢
  have h := g.sub (GraphContact.diagonal (B.local_diag F z))
  have eq : B.calculus.diagonal z F + B.calculus.mixed z F - B.calculus.diagonal z F =
      B.calculus.mixed z F := by abel
  rw [eq] at h
  have m := (h.regular_zero (B.mixed_represents z F)).2
  have eq' : B.calculus.diagonal z F + B.calculus.mixed z F =
      B.calculus.diagonal z F := by rw [m]; abel
  rw [eq']
  exact B.local_diag F z s

#print axioms wide_atom_second
#print axioms wide_atom_local
end Wheeler.Region

namespace ADM.Quantum.Resonance
open Filter
open scoped Topology

def pairLabel : Poly.Wide L := .inr (square, square)

theorem pairLabel_value (e : Point) (N : R) (y : Q) :
    (region.wide (kernel N) e).value y pairLabel = probe e N y := by
  rw [pairLabel, region.wide_right, probe]
  ring

theorem pairLabel_hessian (e : Point) (z : Q) (h : R) :
    (region.wide (kernel (g z).v) e).hessian z pairLabel (inc h) none =
      2 * (translate e h + translate (-e) h) :=
  probe_hessian (region.wide (kernel (g z).v) e) pairLabel e z rfl rfl (pairLabel_value e (g z).v) h

theorem pairLabel_nonlocal (e : Point) (z : Q) (hd : Distinct 0 e) :
    ¬ ∀ s, Contact.Local (Contact.fieldMult J s) (Contact.fieldMult J s)
      ((region.wide (kernel (g z).v) e).hessian z pairLabel) :=
  response_nonlocal e hd _ (pairLabel_hessian e z)

theorem no_polynomial (e : Point) (z : Q) (hd : Distinct 0 e) :
    ¬ ∃ F : Poly L, ∀ y, region.calculus.val y F = probe e (g z).v y := by
  rintro ⟨F,hF⟩
  have he (y : Q) :
      (region.wide (kernel (g z).v) e).value y pairLabel = region.calculus.val y F :=
    (pairLabel_value e _ y).trans (hF y).symm
  exact pairLabel_nonlocal e z hd (region.wide_atom_local _ e pairLabel F he z)

theorem polynomial_iff (e : Point) (z : Q) :
    (∃ F : Poly L, ∀ y, region.calculus.val y F = probe e (g z).v y) ↔ ¬ Distinct 0 e := by
  refine ⟨fun h hd => no_polynomial e z hd h, fun h => ?_⟩
  obtain ⟨a,ha⟩ := (local_density_iff e z).mpr h
  exact ⟨.atom a,ha⟩

theorem no_polynomial_near (z : Q) :
    ∀ᶠ e : Point in 𝓝[≠] 0, ¬ ∃ F : Poly L, ∀ y, region.calculus.val y F = probe e (g z).v y :=
  distinct_near.mono fun e h => no_polynomial e z (by simpa only [zero_add] using h 0)

#print axioms pairLabel_value
#print axioms pairLabel_hessian
#print axioms pairLabel_nonlocal
#print axioms no_polynomial
#print axioms polynomial_iff
#print axioms no_polynomial_near
end ADM.Quantum.Resonance
