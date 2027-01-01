import ADMQuantumAlgebra

/-!
# Polarized identities for the ADM Hamilton–Jacobi equation

The scalar has zero self-interaction, the cosmological constant is
zero, and no dust variable is present. An atom is tested by its
integrated value. The cyclic identity retains three independent
arguments and two arbitrary lapse profiles.
-/
noncomputable section
namespace ADM.Quantum.HJ
open TorusSpace Wheeler
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 750000

abbrev γ (N : R) : L → L → L := (normal (Interaction.const 0) 0 N).N
abbrev U (N : R) : L := (normal (Interaction.const 0) 0 N).U

/-- The metric-symbol derivatives cancel in pairs. Each Hessian occurs
twice, with its two test vectors exchanged after reversing the lapses. -/
private theorem nested_cyclic {Q L V P : Type}
    [AddCommGroup V] [Module ℝ V] [AddCommGroup P] [Module ℝ P]
    {C : Calculus Q L V P} (n m : C.Normal) (z : Q)
    (h : ∀ a b c, n.dA z (m.A z (C.momentum z a)) (C.momentum z b) (C.momentum z c) =
      m.dA z (n.A z (C.momentum z a)) (C.momentum z b) (C.momentum z c)) :
    Poly.CyclicAt (C.value z) n.N m.N := by
  intro a b c
  simp only [Calculus.Normal.nested, h, C.symm]
  ring

theorem gamma_symm (N : R) (z : Q) (a b : L) :
    region.calculus.value z (γ N a b) = region.calculus.value z (γ N b a) :=
  (normal (Interaction.const 0) 0 N).symmetric z a b

theorem cyclicAt (N M : R) (z : Q) :
    Poly.CyclicAt (region.calculus.value z) (γ N) (γ M) :=
  nested_cyclic (normal (Interaction.const 0) 0 N) (normal (Interaction.const 0) 0 M)
    z (highest_order (Interaction.const 0) 0 N M z)

theorem cyclic (N M : R) (z : Q) (a b c : L) :
    region.calculus.value z (γ N a (γ M b c)) +
    region.calculus.value z (γ N b (γ M c a)) +
    region.calculus.value z (γ N c (γ M a b)) =
    region.calculus.value z (γ M a (γ N b c)) +
    region.calculus.value z (γ M b (γ N c a)) +
    region.calculus.value z (γ M c (γ N a b)) :=
  cyclicAt N M z a b c

theorem cyclic_sum (N M : R) (z : Q) (a b c : L) :
    region.calculus.value z (γ N a (γ M b c) + γ N b (γ M c a) + γ N c (γ M a b)) =
    region.calculus.value z (γ M a (γ N b c) + γ M b (γ N c a) + γ M c (γ N a b)) := by
  change avg (region.read z _) = avg (region.read z _)
  simp only [map_add]
  exact cyclic N M z a b c

/-- Before invariance is imposed the exact residual is an ordinary
spatial derivative with its descriptor evaluated at z. -/
theorem gamma_cross (N M : R) (z : Q) (a : L) :
    2 * (region.calculus.value z (γ M a (U N)) -
      region.calculus.value z (γ N a (U M))) =
      region.calculus.value z ((tangent ((g z).metricShift N M)).S a) := by
  rw [gamma_symm M, gamma_symm N, γ, γ,
    ((normal (Interaction.const 0) 0 M).sym z).on_atom,
    ((normal (Interaction.const 0) 0 N).sym z).on_atom,
    (tangent _).value, tangent_X, ← deform_X]
  exact cross (Interaction.const 0) 0 N M z a

theorem gamma_U (N M : R) (z : Q) (a : L)
    (h : ∀ (X : Vec R) (y : Q), region.calculus.value y ((tangent X).S a) = 0) :
    region.calculus.value z (γ N a (U M)) = region.calculus.value z (γ M a (U N)) := by
  have e := gamma_cross N M z a
  rw [h] at e
  linear_combination -e / 2

theorem gamma_shift (X : Vec R) (N : R) (z : Q) (a b : L) :
    region.calculus.value z ((tangent X).S (γ N a b)) =
      -region.calculus.value z (γ (chart.dir X N) a b) +
      region.calculus.value z (γ N ((tangent X).S a) b) +
      region.calculus.value z (γ N a ((tangent X).S b)) := by
  have h : Poly.LieAt (region.calculus.value z) (tangent X).S (γ N) (γ (chart.dir X N)) :=
    ((tangent X).lie_iff (normal (Interaction.const 0) 0 N)
      (normal (Interaction.const 0) 0 (chart.dir X N)) z).mpr
      (kinetic_transport (Interaction.const 0) 0 N X z)
  linear_combination h a b

theorem U_shift (X : Vec R) (N : R) (z : Q) :
    region.calculus.value z ((tangent X).S (U N)) =
      -region.calculus.value z (U (chart.dir X N)) := by
  rw [(tangent X).value]
  exact potential_transport (Interaction.const 0) 0 N X z

#print axioms gamma_symm
#print axioms cyclic
#print axioms cyclic_sum
#print axioms gamma_cross
#print axioms gamma_U
#print axioms gamma_shift
#print axioms U_shift
end ADM.Quantum.HJ
