import Formal.ClockInterveneMenuRecord

/-! The orthogonal quadratures give an exact identity for squared errors. A diagonal button has unit weight and a phase button has half weight. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Menu
open scoped Classical
variable {A B C D O X : Type}
variable {H : A → ℝ}

def cellWeight (p : Button H) : ℝ :=
  if p.val.1 = p.val.2 then 1 else 1/2

def opposite (H : A → ℝ) : Equiv.Perm (Button H) :=
  ⟨fun p => ⟨p.val.swap,p.property.symm⟩,fun p => ⟨p.val.swap,p.property.symm⟩,
   fun _ => rfl,fun _ => rfl⟩

theorem perpendicular (x y : ℂ) :
    ‖y*phase + x*conj phase‖^2 + ‖x*phase + y*conj phase‖^2 = 2*(‖x‖^2 + ‖y‖^2) := by
  have e (u v : ℂ) : u*phase * conj (v*conj phase) = (u * conj v)*I := by
    rw [map_mul,starRingEnd_self_apply,← phase_sq]
    ring
  have h : (y * conj x * I).re = -(x * conj y * I).re := by
    simp only [mul_re,mul_im,conj_re,conj_im,I_re,I_im]
    ring
  have hn : normSq phase = 1 := by rw [← Complex.sq_norm,phase_unit,one_pow]
  simp only [Complex.sq_norm,normSq_add,normSq_mul,normSq_conj,hn,e]
  linarith

variable [Fintype A]

theorem balance (R : Table A) (p : Button H) :
    cellWeight p * ‖weight R (ask p)‖^2 +
    cellWeight (opposite H p) * ‖weight R (ask (opposite H p))‖^2 =
      ‖R p.val.1 p.val.2‖^2 + ‖R (opposite H p).val.1 (opposite H p).val.2‖^2 := by
  obtain ⟨⟨i,j⟩,e⟩ := p
  by_cases h : i = j
  · subst j
    simp [cellWeight,ask,opposite,spot_sum]
  simp only [cellWeight,ask,opposite,Equiv.coe_fn_mk,Prod.swap_prod_mk,h,Ne.symm h,if_false,probe_sum]
  linarith [perpendicular (R i j) (R j i)]

theorem single_square (H : A → ℝ) (R : Table A) :
    ∑ p : Button H, cellWeight p * ‖weight R (ask p)‖^2 =
      ∑ p : Button H, ‖R p.val.1 p.val.2‖^2 := by
  have h := sum_congr (s₁ := univ) rfl (fun p _ => balance R (H := H) p)
  rw [sum_add_distrib,sum_add_distrib,
    Equiv.sum_comp (opposite H) (fun p => cellWeight p * ‖weight R (ask p)‖^2),
    Equiv.sum_comp (opposite H) (fun p => ‖R p.val.1 p.val.2‖^2)] at h
  linarith
end Menu

end ClockNetwork.Intervene.Visibility
