import TorusClipLabels
import TorusAntiWickPhysical

/-! # Momentum reversal in circular labels -/
noncomputable section
namespace ADM.Quantum.Reversal
open TorusSpace Wheeler Filter
open scoped Topology InnerProductSpace ComplexConjugate
open AntiWick (Fock basis basis_left)
open AntiWick.Infinite
open LatticeCharge (Site)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

/-- Interchange the traveling signs, leaving the homogeneous modes alone. -/
def swap : Equiv.Perm AllMode where
  toFun := Sum.map id (fun i => (i.1,!i.2))
  invFun := Sum.map id (fun i => (i.1,!i.2))
  left_inv := by rintro (g|⟨i,b⟩); · rfl
                 cases b <;> rfl
  right_inv := by rintro (g|⟨i,b⟩); · rfl
                  cases b <;> rfl

@[simp] theorem swap_hom (g : Fin 5) : swap (.inl g) = .inl g := rfl

@[simp] theorem swap_wave (i : Site) (d : Bool) :
    swap (.inr (i,d)) = .inr (i,!d) := rfl

@[simp] theorem swap_swap (i : AllMode) : swap (swap i) = i :=
  swap.left_inv i

/-- The swap together with conjugation fixes *both* standing positions. -/
def tau (z : AllMode → ℂ) (i : AllMode) : ℂ := conj (z (swap i))

@[simp] theorem tau_apply (z : AllMode → ℂ) (i : AllMode) :
    tau z i = conj (z (swap i)) := rfl

@[simp] theorem tau_tau (z : AllMode → ℂ) : tau (tau z) = z := by
  funext i
  simp

theorem tau_measurable : Measurable tau := by
  refine measurable_pi_lambda _ fun i => ?_
  exact Complex.continuous_conj.measurable.comp (measurable_pi_apply (swap i))

def tauEquiv : (AllMode → ℂ) ≃ᵐ (AllMode → ℂ) where
  toFun := tau
  invFun := tau
  left_inv := tau_tau
  right_inv := tau_tau
  measurable_toFun := tau_measurable
  measurable_invFun := tau_measurable

#print axioms tau_tau
#print axioms tau_measurable
end ADM.Quantum.Reversal
