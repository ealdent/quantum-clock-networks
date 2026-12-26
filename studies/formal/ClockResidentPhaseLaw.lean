import Formal.ClockResidentPhaseControl

/-! The phase control also has a local stationary realization. Change
the law by a tensor product of one-cell diagonal matrices, holding the
detector fixed. This is a different operator from the original one. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Side
open Finset ComplexConjugate
variable {n : ℕ} {z : ℂ}

def dress (z : ℂ) (f : Point n → ℂ) (w : Point n) := z ^ depth w.1 * f w

theorem factors (z : ℂ) (a : Mask n) :
    z ^ depth a = ∏ j, if a j then z else 1 := by
  rw [depth,Finset.prod_ite,Finset.sum_boole]
  simp

theorem adjoint (z : ℂ) (f g : Point n → ℂ) :
    Law.inner f (dress z g) = Law.inner (dress (conj z) f) g := by
  simp [Law.inner,dress,mul_assoc,mul_left_comm]

theorem inverse (hz : Complex.normSq z = 1) (f : Point n → ℂ) :
    dress (conj z) (dress z f) = f ∧ dress z (dress (conj z) f) = f := by
  have h : conj z * z = 1 := by rw [← Complex.normSq_eq_conj_mul_self,hz,Complex.ofReal_one]
  constructor <;> funext w <;> simp [dress,← mul_assoc,← mul_pow,h,show z * conj z = 1 from by rwa [mul_comm]]

variable (z : ℂ) (h : 2 ≤ n)

def phaseH (f : Point n → ℂ) := dress z ((law plain h).H (dress (conj z) f))

theorem self_adjoint (f g : Point n → ℂ) :
    Law.inner f (phaseH z h g) = Law.inner (phaseH z h f) g := by
  rw [phaseH,phaseH,adjoint,Law.hermitian,adjoint,starRingEnd_self_apply]

theorem positive (f : Point n → ℂ) :
    0 ≤ (Law.inner f (phaseH z h f)).re := by
  rw [phaseH,adjoint]
  exact (law plain h).positive _

theorem fixed (hz : Complex.normSq z = 1) :
    phaseH z h (phased z) = 0 := by
  change dress z ((law plain h).H (dress (conj z) (dress z (ray plain 1)))) = _
  rw [(inverse hz _).1,stationary]
  funext w
  simp [dress]

theorem unique [NeZero n] (hz : Complex.normSq z = 1) (f : Point n → ℂ) :
    (Law.inner f (phaseH z h f)).re = 0 ↔ ∃ c, f = dress z (ray plain c) := by
  rw [phaseH,adjoint]
  change (law plain h).energy (dress (conj z) f) = 0 ↔ _
  rw [ground]
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨c,by rw [← hc,(inverse hz _).2]⟩
  · rintro ⟨c,rfl⟩
    exact ⟨c,(inverse hz _).1⟩

end ClockNetwork.Resident.Ring.Side
