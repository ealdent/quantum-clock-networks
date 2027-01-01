import LocalDensities
import JetVariation

/-!
# A variational derivative by integration by parts

All scalar coefficients and fields are periodic. Each density has a
finite-order variation and a density for every momentum component.
The derivative is checked before and after integration.
-/
noncomputable section
open TorusSpace Filter
open scoped Topology
namespace Wheeler.Density
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000
variable {J : Type}

theorem variation {F : ℝ → Fields J} {v : Fields J}
    (h : ∀ j, JetVariation (fun t => F t j) (v j))
    {f : Density J} (hf : ∀ t, Valid (F t) f) :
    JetVariation (fun t => atField (F t) f) (atField (F 0) (change (fixed v) f)) := by
  induction f with
  | coeff c => exact JetVariation.const c
  | coord j => exact h j
  | plus _ _ ih ik => exact (ih (fun t => (hf t).1)).add (ik (fun t => (hf t).2))
  | times _ _ ih ik => exact (ih (fun t => (hf t).1)).mul (ik (fun t => (hf t).2))
  | spatial i _ ih => exact (ih hf).d i
  | invSqrt g ih =>
    rw [change, atField, slope_at]
    exact (ih (fun t => (hf t).1)).invSqrt (G := fun t => atField (F t) (invSqrt g))
      (hf 0).2 (Eventually.of_forall fun t x => root_eval (hf t).2 x)

def adj [DecidableEq J] : Density J → Density J → J → Density J
  | coeff _, _, _ => coeff 0
  | coord i, w, j => if j = i then w else coeff 0
  | plus f g, w, j => plus (adj f w j) (adj g w j)
  | times f g, w, j => plus (adj f (times w g) j) (adj g (times w f) j)
  | spatial i f, w, j => adj f (times (coeff (-1)) (spatial i w)) j
  | invSqrt f, w, j => adj f (times w (slope (invSqrt f))) j

variable [DecidableEq J]

theorem valid_adj {z : Fields J} {f w : Density J}
    (hf : Valid z f) (hw : Valid z w) (j : J) : Valid z (adj f w j) := by
  induction f generalizing w with
  | coeff => trivial
  | coord i => rw [adj]; split <;> first | exact hw | trivial
  | plus _ _ h g => exact ⟨h hf.1 hw,g hf.2 hw⟩
  | times _ _ h g => exact ⟨h hf.1 ⟨hw,hf.2⟩,g hf.2 ⟨hw,hf.1⟩⟩
  | spatial i f h => exact h hf ⟨trivial,hw⟩
  | invSqrt f h => exact h hf.1 ⟨hw,trivial,⟨hf,hf⟩,hf⟩


variable [Fintype J]

private theorem stokes_pair (i : Fin 3) (f g : R) :
    avg (f * chart.d i g) = avg (-1 * chart.d i f * g) := by
  have p := stokes i (f*g)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add] at p
  rw [show -1 * chart.d i f * g = -(g * chart.d i f) by ring, map_neg]
  exact eq_neg_of_add_eq_zero_left p

theorem adjoint (z v : Fields J) (f w : Density J) :
    avg (atField z w * atField z (change (fixed v) f)) =
    ∑ j, avg (atField z (adj f w j) * v j) := by
  induction f generalizing w with
  | coeff => simp [adj, change, atField]
  | coord i =>
    rw [Finset.sum_eq_single i]
    · simp [adj, change, atField, fixed]
    · intro j _ h
      simp [adj, h, atField]
    · simp
  | plus f g hf hg =>
    simp only [adj, change, atField, mul_add, add_mul, map_add, Finset.sum_add_distrib]
    exact congrArg₂ (·+·) (hf w) (hg w)
  | times f g hf hg =>
    simp only [adj, change, atField, add_mul, map_add, Finset.sum_add_distrib]
    rw [← hf, ← hg, ← map_add]
    congr 1
    simp only [atField]
    ring
  | spatial i f hf =>
    simp only [adj, change, atField]
    rw [← hf]
    exact stokes_pair i (atField z w) (atField z (change (fixed v) f))
  | invSqrt f hf =>
    simp only [adj, change, atField]
    rw [← hf, atField, mul_assoc]

#print axioms variation
#print axioms valid_adj
#print axioms adjoint
end Wheeler.Density
