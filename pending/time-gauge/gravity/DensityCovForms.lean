import DensityCovWard
import DensityCovMean

/-! # Classification of invariant bilinear forms on the smooth torus -/
noncomputable section
namespace ADM.Quantum.DensityCov
open TorusSpace
set_option synthInstance.maxHeartbeats 180000
set_option maxHeartbeats 700000

variable {w : ℝ} {B : Form}

theorem rho_half_pair (i : Fin 3) (h f g : R) :
    ρ (1/2) i h f * g + f * ρ (1/2) i h g = chart.d i (h*(f*g)) := by
  apply eval_ext
  intro x
  simp only [ρ,Derivation.leibniz,smul_eq_mul,map_smul,map_mul,map_add]
  ring

theorem Ward.half (H : Ward (1/2) B) (f g : R) : B f g = B 1 1 * avg (f*g) := by
  rw [H.product (by norm_num) (by norm_num),average_unique (B 1) H.unit_deriv,
    smul_eq_mul,mul_comm]

theorem Ward.one_deriv (H : Ward 1 B) (i : Fin 3) (h f : R) :
    B (chart.d i h) f = 0 := by
  simpa only [one_mul,sub_self,zero_mul] using H.derivative i h f

theorem Ward.one (H : Ward 1 B) (f g : R) : B f g = B 1 1 * avg f * avg g := by
  have e : B f g = avg f * B 1 g :=
    average_unique (B.flip g) (fun i h => H.one_deriv i h g) f
  rw [e,average_unique (B 1) H.unit_deriv g,smul_eq_mul]
  ring

theorem ward_half {c : ℝ} (h : ∀ f g, B f g = c * avg (f*g)) : Ward (1/2) B := by
  intro i a f g
  rw [h,h,← mul_add,← map_add,rho_half_pair,stokes,mul_zero]

theorem ward_one {c : ℝ} (h : ∀ f g, B f g = c * avg f * avg g) : Ward 1 B := by
  intro i a f g
  rw [h,h,rho_full,rho_full,stokes,stokes]
  ring

/-- A classification without a topology or inner product on the test algebra. -/
theorem ward_iff : Ward w B ↔ B = 0 ∨
    (w = 1/2 ∧ ∀ f g, B f g = B 1 1 * avg (f*g)) ∨
    (w = 1 ∧ ∀ f g, B f g = B 1 1 * avg f * avg g) := by
  constructor
  · intro H
    by_cases hh : w = 1/2
    · subst w
      exact Or.inr (Or.inl ⟨rfl,H.half⟩)
    by_cases ho : w = 1
    · subst w
      exact Or.inr (Or.inr ⟨rfl,H.one⟩)
    left
    exact LinearMap.ext fun f => LinearMap.ext fun g => H.zero hh ho f g
  · rintro (rfl | ⟨rfl,h⟩ | ⟨rfl,h⟩)
    · intro i a f g
      exact zero_add _
    · exact ward_half h
    · exact ward_one h

#print axioms rho_half_pair
#print axioms Ward.half
#print axioms Ward.one_deriv
#print axioms Ward.one
#print axioms ward_half
#print axioms ward_one
#print axioms ward_iff
end ADM.Quantum.DensityCov
