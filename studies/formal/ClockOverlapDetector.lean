import Formal.ClockOverlapTension

/-! Real, undirected couplings. Compare the amplitudes on each
compatible edge and charge a small positive cost for the sum at a
vertex. The sum is an actual binary projection on the two readings. -/
noncomputable section
namespace ClockNetwork.Overlap
open Finset Resident ComplexConjugate
variable {V : Type}

abbrev Wave (V : Type) := V × Bool → ℂ
def plus (f : Wave V) (x : V × Bool) := (f x + f (exchange x)) / 2

theorem plus_again (f : Wave V) : plus (plus f) = plus f := by
  funext x
  have r : exchange (exchange x) = x := by simp [exchange]
  rw [plus,plus,plus,r]
  ring

variable [Fintype V]

theorem adjoint (e : V ≃ V) (f g : V → ℂ) :
    Law.inner f (g ∘ e.symm) = Law.inner (f ∘ e) g := by
  rw [Law.inner,Law.inner,← Equiv.sum_comp e (fun x => conj (f x) * (g ∘ e.symm) x)]
  simp

theorem plus_self (f g : Wave V) : Law.inner f (plus g) = Law.inner (plus f) g := by
  have k := adjoint exchange f g
  change (∑ x, conj (f x) * g (exchange x)) = ∑ x, conj (f (exchange x)) * g x at k
  simp only [Law.inner,plus,map_div₀,map_add,map_ofNat,mul_div_assoc',div_mul_eq_mul_div,
    mul_add,add_mul]
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,k]

variable (e : V ≃ V) (s : V → Bool) (μ : ℝ)
def delta (f : Wave V) (x : V × Bool) := f x - f (join e s x)
def H (f : Wave V) (x : V × Bool) :=
  (f x - f (join e s x)) + (f x - f ((join e s).symm x)) + μ * plus f x

theorem reindex (f g : Wave V) :
    (∑ x, conj (f (join e s x)) * g (join e s x)) = Law.inner f g :=
  Equiv.sum_comp (join e s) (fun x => conj (f x) * g x)

theorem form (f g : Wave V) :
    Law.inner f (H e s μ g) = Law.inner (delta e s f) (delta e s g) +
      μ * Law.inner (plus f) (plus g) := by
  have k := adjoint (join e s) f g
  have t := reindex e s f g
  rw [Law.inner] at t
  simp only [Law.inner,Function.comp_apply] at k
  rw [← plus_self,plus_again]
  simp only [H,Law.inner,delta,map_sub,mul_add,mul_sub,sub_mul,sum_add_distrib,
    sum_sub_distrib,k,t,mul_sum,mul_left_comm (μ:ℂ)]
  ring

theorem hermitian (f g : Wave V) : Law.inner f (H e s μ g) = Law.inner (H e s μ f) g := by
  have sym (a b : Wave V) : Law.inner a b = conj (Law.inner b a) := by
    simp [Law.inner,mul_comm]
  rw [sym (H e s μ f),form,form,map_add,map_mul,Complex.conj_ofReal,
    ← sym (delta e s f),← sym (plus f)]

def energy (f : Wave V) := (Law.inner f (H e s μ f)).re

theorem budget (f : Wave V) :
    energy e s μ f = Law.mass (delta e s f) + μ * Law.mass (plus f) := by
  simp [energy,form,Law.norm]

end ClockNetwork.Overlap
