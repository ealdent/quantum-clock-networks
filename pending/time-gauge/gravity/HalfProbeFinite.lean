import HalfProbeDelta

/-! # The shift order of a local density has a uniform finite bound

The order is chosen for a density representative before fixing the
metric, test function, or infinitesimal shift. The proof is structural.
-/
noncomputable section
namespace ADM.Quantum.Half.Dual
open TorusSpace Wheeler HJ Algebraic
set_option synthInstance.maxHeartbeats 230000
set_option maxHeartbeats 1000000

def BoundedJet (F : Q → R → R) : Prop :=
  ∃ K : ℕ, ∀ (t : R) (z : Q), (delta t)^[K] (F z) = 0

namespace BoundedJet
variable {F G : Q → R → R}

theorem add (h : BoundedJet F) (g : BoundedJet G) :
    BoundedJet fun z x => F z x + G z x := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨l,hl⟩ := g
  refine ⟨max k l,fun t z => ?_⟩
  funext x
  rw [top_add,top_extend t (F z) (le_max_left k l) (hk t z),
    top_extend t (G z) (le_max_right k l) (hl t z)]
  simp

theorem mul (h : BoundedJet F) (b : Q → R) :
    BoundedJet fun z x => b z * F z x := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,fun t z => ?_⟩
  funext x
  rw [top_mul,hk t z,Pi.zero_apply,mul_zero]

theorem d (h : BoundedJet F) (i : Fin 3) :
    BoundedJet fun z x => chart.d i (F z x) := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k+1,fun t z => top_d_zero t (F z) k i (hk t z)⟩

theorem ident : BoundedJet fun _ x => x :=
  ⟨1,fun t _ => funext fun u => sub_self (t*u)⟩

theorem axis (j : J) :
    BoundedJet fun z u => project region.flip ((tangent (axisX u)).X z) j := by
  simp only [tangent_X,project_pack _ (Symbol.v_sym _ _ _)]
  rcases j with _ | ⟨i,j⟩
  · change BoundedJet (fun z u => chart.dir (axisX u) (phi z))
    simp only [axisX,Positivity.axis_dir]
    simpa only [mul_comm] using ident.mul (fun z => chart.d 0 (phi z))
  · change BoundedJet fun z u => lie chart (axisX u) (g z).q i j
    have e (z : Q) (u : R) : lie chart (axisX u) (g z).q i j =
        chart.d 0 ((g z).q i j) * u + (g z).q 0 j * chart.d i u +
          (g z).q i 0 * chart.d j u := by
      rw [lie,Finset.sum_eq_single 0]
      · simp only [axisX,Positivity.axisShift,ite_true]
        ring
      · intro a _ ha
        simp [axisX,Positivity.axisShift,ha]
      · simp
    simp only [e]
    exact ((ident.mul _).add ((ident.d i).mul _)).add ((ident.d j).mul _)

theorem density (a : Density J) :
    BoundedJet (fun z u => Density.tangent z.val a
      (project region.flip ((tangent (axisX u)).X z))) := by
  induction a with
  | coeff _ => exact ⟨0,fun _ _ => rfl⟩
  | coord j => exact axis j
  | plus _ _ h g => exact h.add g
  | times f g h k =>
    exact (h.mul (fun z => Density.atField z.val g)).add
      (k.mul (fun z => Density.atField z.val f))
  | spatial i _ h => exact h.d i
  | invSqrt f h =>
    exact h.mul (fun z => Density.atField z.val (Density.slope (Density.invSqrt f)))

end BoundedJet

theorem finite_jet (a : L) :
    ∃ K : ℕ, ∀ (t : R) (z : Q), (delta t)^[K] (jet a z) = 0 :=
  BoundedJet.density (region.expr a)

#print axioms BoundedJet.axis
#print axioms BoundedJet.density
#print axioms finite_jet
end ADM.Quantum.Half.Dual
