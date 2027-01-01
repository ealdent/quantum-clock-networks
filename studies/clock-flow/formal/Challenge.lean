import ClockFlow.Constraint
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! One compensating reference probe tests an entire grounded operator.
Only the target interior response needs to be nonsingular. -/
noncomputable section
namespace ClockFlow.Tag

variable {R B C : Type*} [AddCommGroup R] [Module ℂ R] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C]

structure Test (R B C : Type*) [AddCommGroup R] [Module ℂ R] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] where
  J : R →ₗ[ℂ] B
  S : B →ₗ[ℂ] R
  D : B →ₗ[ℂ] C
  P : C →ₗ[ℂ] B
  θ : R ≃ₗ[ℂ] R
  r : ℂ
  nr : r ≠ 0

namespace Test
variable (a : Test R B C)
    (K : B ≃ₗ[ℂ] B) (L : B →ₗ[ℂ] B)

def read : (R × B) →ₗ[ℂ] C := a.r⁻¹ • a.D.comp (LinearMap.snd _ R B)

def residual : (R × B) →ₗ[ℂ] R × B :=
  let d := K.symm.toLinearMap.comp (LinearMap.snd _ R B - a.J.comp (LinearMap.fst _ R B))
  ((a.θ.toLinearMap.comp (LinearMap.fst _ R B)) - a.S.comp d).prod
    (d + a.P.comp a.read)

def compressed (M : B →ₗ[ℂ] B) := a.D.comp (M.comp a.P)
def mismatch := a.compressed K.toLinearMap - a.compressed L

def reference (w : C) := a.θ.symm (-a.S (a.P w))

def Matched := ∀ w, a.D (a.J (a.reference w)) = a.r • w + a.compressed L w

def lift (w : C) : R × B := (a.reference w, a.J (a.reference w) - K (a.P w))

def adjust (e : R × B) := a.θ.symm (e.1 + a.S e.2)
def repair (e : R × B) := a.J (a.adjust e) + K e.2

theorem rows (u : R × B) :
    let d := K.symm (u.2-a.J u.1)
    a.residual K u = (a.θ u.1-a.S d, d + a.P (a.read u)) := rfl

theorem reconstruction (u : R × B) :
    u = a.lift K (a.read u) + (a.adjust (a.residual K u),a.repair K (a.residual K u)) := by
  have e : a.reference (a.read u) + a.adjust (a.residual K u) = u.1 := by
    rw [reference,adjust,← map_add,rows]
    simp
    abel
  apply Prod.ext
  · exact e.symm
  change u.2 = _ + a.repair K _
  rw [repair]
  change u.2 = a.J (a.reference _) - K (a.P _) + _
  rw [show ∀ (v w q t : B), v-w+(q+t)=v+q+(t-w) from fun _ _ _ _ => by abel,
    ← map_add,e]
  simp only [rows,map_add,LinearEquiv.apply_symm_apply,add_sub_cancel_right,add_sub_cancel]

theorem identity (h : a.Matched L) (u : R × B) :
    a.mismatch K L (a.read u) = a.D (a.repair K (a.residual K u)) := by
  have j := congrArg (fun v : R × B => a.D v.2) (a.reconstruction K u)
  change a.D u.2 = a.D ((a.J (a.reference _) - K (a.P _)) + _) at j
  rw [map_add,map_sub,h] at j
  have b : a.r • a.read u = a.D u.2 := by
    change a.r • a.r⁻¹ • a.D u.2 = _
    rw [smul_smul,mul_inv_cancel₀ a.nr,one_smul]
  rw [b] at j
  change a.D (K (a.P _)) - a.compressed L _ = _
  calc
    _ = a.D u.2 - (a.D u.2 + a.compressed L (a.read u) - a.D (K (a.P (a.read u)))) := by abel
    _ = _ := sub_eq_iff_eq_add.mpr (j.trans (add_comm _ _))

end Test
end ClockFlow.Tag
