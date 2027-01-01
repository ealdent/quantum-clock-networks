import ForcedPairing
import ForcedBoundAxes

/-! # Densitized covariant diagonals from constants and normal generators -/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ Weight
set_option synthInstance.maxHeartbeats 220000
set_option maxHeartbeats 1100000

variable {W : Submodule ℂ Wave} {u : Interaction} {Λ : ℝ} {i j : I}
  {p q r : Covectors}

theorem Realized.symm (h : Realized W p q) : Realized W q p := by
  obtain ⟨a,ha,ea⟩ := h
  exact ⟨a,ha,fun z => by rw [ea,paired,paired,Symbol.A_test]⟩

theorem Realized.add (a : Realized W p r) (b : Realized W q r) :
    Realized W (p+q) r := by
  obtain ⟨x,hx,ex⟩ := a
  obtain ⟨y,hy,ey⟩ := b
  refine ⟨x+y,W.add_mem hx hy,fun z => ?_⟩
  rw [Submodule.coe_add,Pi.add_apply,ex,ey,← Complex.ofReal_add,paired,paired,paired,
    Pi.add_apply,Symbol.test_swap integral (p z+q z),Symbol.test_add,
    Symbol.test_swap integral (p z),Symbol.test_swap integral (q z)]

theorem Realized.sub (a : Realized W p r) (b : Realized W q r) :
    Realized W (p-q) r := by
  obtain ⟨x,hx,ex⟩ := a
  obtain ⟨y,hy,ey⟩ := b
  refine ⟨x-y,W.sub_mem hx hy,fun z => ?_⟩
  rw [Submodule.coe_sub,Pi.sub_apply,ex,ey,← Complex.ofReal_sub,paired,paired,paired,
    Pi.sub_apply,Symbol.test_swap integral (p z-q z),Symbol.test_sub,
    Symbol.test_swap integral (p z),Symbol.test_swap integral (q z)]

theorem Realized.axis (e : ∀ f, Harmonic i f → Realized W (finger u Λ f) q) :
    Realized W (diagonal u Λ i) q := by
  have d := ((e 1 (Or.inl rfl)).sub (e _ (Or.inr (Or.inl rfl)))).sub
    (e _ (Or.inr (Or.inr rfl)))
  exact d.add d

theorem Generates.diagonal_pair (h : Generates W u Λ i j) :
    Realized W (diagonal u Λ i) (diagonal u Λ j) :=
  Realized.axis fun _ ha => (Realized.axis fun _ hb => (h.realize ha hb).symm).symm

theorem paired_diagonal (u : Interaction) (Λ : ℝ) (i : I) (z : Q) :
    paired (diagonal u Λ (i+1)) (diagonal u Λ (i+2)) z =
      -4 * region.calculus.value z (lower i) := by
  rw [paired,diagonal_eq,diagonal_eq,Symbol.test,axis_lower,mul_one,mul_one,mul_one]
  change avg (-4 * region.read z (lower i)) = -4 * avg (region.read z (lower i))
  have e : (-4:R) * region.read z (lower i) = (-4:ℝ) • region.read z (lower i) := by
    rw [Algebra.smul_def,show (4:ℝ) = 1+1+1+1 by norm_num,map_neg,map_add,map_add,map_add,map_one]
    ring
  rw [e,map_smul,smul_eq_mul]

theorem Generates.lower_mem (h : Generates W u Λ (i+1) (i+2)) :
    atom (lower i) ∈ W := by
  obtain ⟨a,ha,ea⟩ := h.diagonal_pair
  have e : a = (-4:ℂ) • atom (lower i) := by
    apply Subtype.ext
    funext z
    rw [ea,paired_diagonal,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,atom_apply]
    push_cast
    rfl
  rw [e] at ha
  exact unscale (by norm_num : (-4:ℂ) ≠ 0) ha

#print axioms Realized.symm
#print axioms Realized.sub
#print axioms Realized.axis
#print axioms Generates.diagonal_pair
#print axioms paired_diagonal
#print axioms Generates.lower_mem
end ADM.Quantum.Forced
