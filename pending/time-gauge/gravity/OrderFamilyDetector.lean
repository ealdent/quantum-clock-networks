import OrderFamilyRecover

/-! # An injective clock readout on the two all-order solutions -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

namespace Order
open Filter
open scoped Topology

namespace Family
variable {B : Theory} {S : Sector B} {n k l : ℤ} {p q : E}

namespace Lifted

variable (P : Lifted B) (i : ℕ) (b d : ℂ) {z : Q}

open ShapeTime (Regular reference)
open Mellin (normalization recovered)
open Moving (phaseAt detector visit)
open HalfFock (embed)
open HalfFock.Oscillator.Profile.Readout (probability)

/-- Fix the normalization once per reference shape. -/
def calibration (B : Theory) (z : Q) (d : ℂ) := d / (normalization B.m z : ℂ)

def wave (z : Q) : Q → ℂ := P.answer i b (calibration B z d) []

def Recovers (B : Theory) (w : Q → ℂ) (y : Q) (v : HalfFock.P) :=
  ∀ h, Tendsto (fun t => sample B w t
        (Retarded.fixed y (HalfFock.Oscillator.amp B.m • (nu y * h)))) atTop (𝓝 (v.val h))

theorem same_reference (hm : 0 < B.m) (hz : Regular z) {y : Q} (hy : Regular y)
    (he : reference y = reference z) (v : HalfFock.P) :
    Recovers B (P.wave i b d z) y v ↔ v = recovered hm (branch_ne B) hy b d := by
  have hn : (normalization B.m z:ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Mellin.normalization_pos hm hz).ne'
  have eq : normalization B.m y = normalization B.m z := by rw [normalization,he]; rfl
  unfold Recovers wave
  rw [P.recover _ _ _ hm hy,Mellin.rawSection,calibration,eq,div_mul_cancel₀ _ hn,
    Mellin.recovered_eq]

theorem unique_samples (hm : 0 < B.m) (hz : Regular z) (s : ℝ) :
    ∃! v, Recovers B (P.wave i b d z) (visit B.c s z) v := by
  have e := P.same_reference i b d hm hz (Moving.visit_regular B.c s hz)
    (Moving.visit_reference B.c s z)
  exact ⟨_,(e _).mpr rfl,fun v h => (e v).mp h⟩

theorem injective (hm : 0 < B.m) (hz : Regular z) :
    Function.Injective (fun a : ℂ × ℂ => P.wave i a.1 a.2 z) := by
  rintro ⟨u,v⟩ ⟨u',v'⟩ (e : P.wave i u v z = P.wave i u' v' z)
  have a := (P.same_reference i u v hm hz hz rfl _).mpr rfl
  rw [e] at a
  have k := (P.same_reference i u' v' hm hz hz rfl _).mp a
  apply Mellin.boundary_injective hm (branch_ne B) hz
  exact congrArg (fun p : HalfFock.P => p.val) k

theorem conditional (hm : 0 < B.m) (hz : Regular z) (s t : ℝ)
    {v : HalfFock.P} (h : Recovers B (P.wave i 1 (phaseAt B.m t) z) (visit B.c s z) v) :
    probability (detector (reference z)) (embed v) = (1 + Real.cos (B.m*(t-s))) / 2 := by
  rw [(P.same_reference i 1 _ hm hz (Moving.visit_regular B.c s hz)
    (Moving.visit_reference B.c s z) v).mp h]
  exact Mellin.boundary_hand hm (branch_ne B) hz s t

#print axioms same_reference
#print axioms unique_samples
#print axioms injective
#print axioms conditional

end Lifted
end Family
end Order

end ADM.Quantum.Response
