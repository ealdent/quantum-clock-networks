import SplitSemiCriticalTrace

/-! # Scaling of the inner divided commutator for arbitrary lapses -/
noncomputable section
namespace ADM.Split.Semi
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat Three
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}

/-- The actual tree with zero background and Planck parameter d². -/
def criticalTree (j : ℕ) (d : ℝ) (t : SplitLimit.Tree Slot) : End :=
  tree (fun _ : Unit => d^2) (fun _ => displaced (Fock (W.index j)) 0 d) t ()

theorem criticalTree_fork (j : ℕ) (d : ℝ) (t u : SplitLimit.Tree Slot) :
    criticalTree j d (.fork t u) =
    ((d : ℂ)^2)⁻¹ • Repeat.act (criticalTree j d t) (criticalTree j d u) := by
  rw [act_def, smul_smul, ← Complex.ofReal_pow]
  rfl

theorem criticalTree_normal (j : ℕ) (d : ℝ) (f : R) :
    criticalTree j d (C f) =
      (d : ℂ)^10 • density j kinetic f + (d : ℂ)^8 • density j potential f :=
  normal_scale_action j d f

private theorem separated_pair (K U L V : End) (x y : ℂ)
    (h : Repeat.act K L = 0) (k : Repeat.act U V = 0) :
    Repeat.act (x • K + y • U) (x • L + y • V) =
      (x * y) • Repeat.act (K + U) (L + V) := by
  simp only [Three.act_add, Three.act_scalar, map_add, map_smul, h, k, smul_zero,
    zero_add, add_zero, smul_add, smul_smul, mul_comm y x]

attribute [local irreducible] kinetic potential

theorem criticalTree_pair (j : ℕ) (d : ℝ) (hd : d ≠ 0) (f g : R) :
    criticalTree j d (.fork (C f) (C g)) =
      (d : ℂ)^16 • Repeat.act (W.action (normal f) j) (W.action (normal g) j) := by
  rw [criticalTree_fork, criticalTree_normal, criticalTree_normal,
    separated_pair _ _ _ _ _ _ (kinetic_commutes j f g) (potential_commutes j f g),
    normal_split j f, normal_split j g, smul_smul]
  have hz := Complex.ofReal_ne_zero.mpr hd
  rw [← pow_add, show (10 : ℕ) + 8 = 2 + 16 by decide,
    pow_add, inv_mul_cancel_left₀ (pow_ne_zero _ hz)]

#print axioms criticalTree
#print axioms criticalTree_fork
#print axioms criticalTree_normal
#print axioms criticalTree_pair

end ADM.Split.Semi
