import ForcedPrincipalBase
import ForcedPrincipalSymbol
import ForcedMinorBase

/-!
# The second difference is the principal metric tensor

The equality holds as a smooth field, before averaging and without a
choice of test variation. The scalar entry of the result is zero.
-/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 215000
set_option maxHeartbeats 1400000

private theorem scaled_sym (p : Symbol.Field R) (h : Sym p.1) (r : R) :
    Sym (r • p).1 := by
  intro i j
  simp only [Prod.smul_fst,Pi.smul_apply,h i j]

private theorem move_scale (r : R) (p h : Symbol.Field R) :
    Symbol.test integral h (r • p) = Symbol.test integral p (r • h) := by
  rw [Symbol.test,Symbol.test,Symbol.contract_mul,Symbol.contract_mul,
    Symbol.contract_swap h p]

theorem diff2_test (P : R → Symbol.Field R) (a b f : R) (p : Symbol.Field R) :
    Symbol.test integral (diff2 P a b f) p =
      Symbol.test integral (P (a*b*f)) p -
      Symbol.test integral (P (b*f)) (a • p) -
      Symbol.test integral (P (a*f)) (b • p) +
      Symbol.test integral (P f) ((a*b) • p) := by
  rw [diff2,Symbol.test_swap,Symbol.test_add,Symbol.test_sub,Symbol.test_sub,
    Symbol.test_swap integral p (P _),move_scale a _ p,move_scale b _ p,move_scale (a*b) _ p]

theorem diff2_potMom_test (u : Interaction) (Λ : ℝ) (z : Q) (a b f : R)
    (p : Symbol.Field R) (hp : Sym p.1) :
    Symbol.test integral (diff2 (potMom u Λ z) a b f) p =
      Symbol.test integral (principal (g z) a b f) p := by
  rw [diff2_test,potMom_test _ _ _ _ _ hp,
    potMom_test _ _ _ _ _ (scaled_sym p hp a),
    potMom_test _ _ _ _ _ (scaled_sym p hp b),
    potMom_test _ _ _ _ _ (scaled_sym p hp (a*b))]
  exact variation_difference (g z) (u.state z) Λ integral a b f p hp

private theorem field_ext (p q : Symbol.Field R) (hp : Sym p.1) (hq : Sym q.1)
    (e : ∀ h : Symbol.Field R, Sym h.1 →
      Symbol.test integral p h = Symbol.test integral q h) : p = q := by
  apply packEquiv.injective
  change pack p = pack q
  apply sub_eq_zero.mp
  apply pairing_separates
  intro v
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
  have s := e (unpack (project region.flip v)) (project_sym v)
  rw [← pairing_pack,← pairing_pack,pack_unpack,← pairing_project,← pairing_project,
    project_pack _ hp,project_pack _ hq] at s
  exact s

private theorem source_sym (m : Metric chart) (a b f : R) :
    Sym (principal m a b f).1 := by
  have h : Sym (crossGrad a b) := by
    intro i j
    simp only [crossGrad,outer,Pi.add_apply]
    ring
  intro i j
  simp only [principal,Pi.smul_apply,Pi.sub_apply,m.sb i j,both_sym _ h i j]

private theorem difference_sym (u : Interaction) (Λ : ℝ) (z : Q) (a b f : R) :
    Sym (diff2 (potMom u Λ z) a b f).1 := by
  intro i j
  simp only [diff2,Prod.fst_add,Prod.fst_sub,Prod.smul_fst,Pi.add_apply,
    Pi.sub_apply,Pi.smul_apply,potMom_sym u Λ z _ i j]

/-- Both weights are independent smooth functions. The only surviving
term is the metric principal symbol, for every scalar interaction and Λ. -/
theorem diff2_potMom (u : Interaction) (Λ : ℝ) (z : Q) (a b f : R) :
    diff2 (potMom u Λ z) a b f = principal (g z) a b f :=
  field_ext _ _ (difference_sym u Λ z a b f) (source_sym (g z) a b f)
    (diff2_potMom_test u Λ z a b f)

#print axioms diff2_test
#print axioms diff2_potMom_test
#print axioms diff2_potMom
end ADM.Quantum.Forced
