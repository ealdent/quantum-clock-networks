import NormalReach
import NormalAct

/-! # Position readings may be defined only on a subspace of the integrated labels -/
noncomputable section
namespace ADM.Quantum.NormalField
open TorusSpace Wheeler HJ Weight
open scoped InnerProductSpace
open Erase
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048

variable {D E : Type*} [AddCommGroup D] [Module ℂ D]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A partial, real-linear, commuting representation of integrated readings.
There is no premise that an operator exists for every reading. -/
structure Positions (D : Type*) [AddCommGroup D] [Module ℂ D] where
  acts : Integrated → Op D → Prop
  single : ∀ {x A B}, acts x A → acts x B → A = B
  unit : acts (ofLabel 1) 1
  add : ∀ {x y A B}, acts x A → acts y B → acts (x+y) (A+B)
  scale : ∀ {x A} (c : ℝ), acts x A → acts (c • x) ((c:ℂ) • A)
  commute : ∀ {x y A B}, acts x A → acts y B → move A B = 0

namespace Positions
variable (R₀ : Positions D)

/-- One value of the differential rule, only when the second reading acts. -/
def differentiates (K A : Op D) (p : L) (x : Integrated) : Prop :=
  ∀ B, R₀.acts x B → R₀.acts (push p x) ((1/2:ℂ) • move (move K A) B)

def existsSym (j : D →ₗ[ℂ] E) (x : Integrated) : Prop :=
  ∃ A, R₀.acts x A ∧ Sym j A

variable {R₀} {j : D →ₗ[ℂ] E} {x y : Integrated}

theorem existsSym.add (h : R₀.existsSym j x) (g : R₀.existsSym j y) :
    R₀.existsSym j (x+y) := by
  obtain ⟨A,hA,a⟩ := h
  obtain ⟨B,hB,b⟩ := g
  exact ⟨_,R₀.add hA hB,a.add b⟩

theorem existsSym.scale (h : R₀.existsSym j x) (c : ℝ) :
    R₀.existsSym j (c • x) := by
  obtain ⟨A,hA,a⟩ := h
  exact ⟨_,R₀.scale _ hA,a.scale _ (Complex.conj_ofReal _)⟩

theorem existsSym.vary {K A : Op D} {p : L} (h : R₀.existsSym j x)
    (k : Sym j K) (a : Sym j A) (diff : R₀.differentiates K A p x) :
    R₀.existsSym j (push p x) := by
  obtain ⟨B,hB,b⟩ := h
  exact ⟨_,diff _ hB,((k.move a).move b).scale _ (by simp only [map_div₀,map_one,map_ofNat])⟩

theorem differentiates.rate {K A B C : Op D} {p : L}
    (diff : R₀.differentiates K A p x) (h : R₀.acts x B) (g : R₀.acts y C)
    (r : ℝ) (e : push p x = r • y) :
    move (move K A) B = (2*(r:ℂ)) • C := by
  have q := diff _ h
  rw [e] at q
  have w := congrArg (fun t : Op D => (2:ℂ) • t) (R₀.single q (R₀.scale _ g))
  dsimp only at w
  rw [smul_smul,smul_smul,show (2:ℂ)*(1/2) = 1 by norm_num,one_smul] at w
  exact w

end Positions
#print axioms Positions.existsSym.add
#print axioms Positions.existsSym.scale
#print axioms Positions.existsSym.vary
#print axioms Positions.differentiates.rate
end ADM.Quantum.NormalField
