import SplitTimeFrame

/-! # Weighted time labels with a quadratic support bound -/
noncomputable section
namespace ADM.Split.Clock
open Finset
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 900000
set_option maxRecDepth 2200

/-- A finite clock measurement retaining only quadratically many active
labels of a given time frame. The times and label set stay unchanged. -/
structure ThinFrame {m : ℕ} {E : Fin m → ℝ} (F : TimeFrame E) where
  p : Fin F.n → ℝ
  nonneg : ∀ a, 0 ≤ p a
  total : ∑ a, p a = 1
  tight : ∀ i l, ∑ a, (p a:ℂ) * conj (phase (E i) (F.time a)) * phase (E l) (F.time a) =
    if i = l then 1 else 0
  support_le : (univ.filter fun a => 0 < p a).card ≤ 2*m^2 + 1

namespace ThinFrame
variable {m : ℕ} {E : Fin m → ℝ} {F : TimeFrame E}

/-- Positive-weight labels. Zero rows are omitted here. -/
def active (W : ThinFrame F) := univ.filter fun a => 0 < W.p a

@[simp] theorem mem_active (W : ThinFrame F) (a : Fin F.n) :
    a ∈ W.active ↔ 0 < W.p a := by simp [active]

theorem active_upper (W : ThinFrame F) : W.active.card ≤ 2*m^2 + 1 :=
  W.support_le

/-- Weighted measurement vector in the conjugate clock. -/
def tick (W : ThinFrame F) (a : Fin F.n) : ℓ²(Fin m,ℂ) :=
  stateOfFamily (fun i => (Real.sqrt (W.p a) : ℂ) * phase (E i) (F.time a))
    (hasSum_fintype _).summable

@[simp] theorem tick_apply (W : ThinFrame F) (a : Fin F.n) (i : Fin m) :
    W.tick a i = (Real.sqrt (W.p a) : ℂ) * phase (E i) (F.time a) := rfl

end ThinFrame

#print axioms ThinFrame
#print axioms ThinFrame.nonneg
#print axioms ThinFrame.total
#print axioms ThinFrame.tight
#print axioms ThinFrame.support_le
#print axioms ThinFrame.active
#print axioms ThinFrame.mem_active
#print axioms ThinFrame.active_upper
#print axioms ThinFrame.tick
#print axioms ThinFrame.tick_apply
end ADM.Split.Clock
