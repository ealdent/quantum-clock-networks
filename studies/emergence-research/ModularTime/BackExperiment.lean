import ModularTime.BackResult

noncomputable section
namespace ModularTime.ReturnTest
open Set Filter Submodule
open scoped InnerProductSpace ComplexConjugate Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

variable {A : Detector H} {B : Detector K} {m : ℕ}

namespace Detector

variable (A : Detector H)

def returned (x : H) := ‖outer A.g x‖^2
def yes (w : Word) := A.returned (A.state w)
def firstNo (t : ℝ) (w : Word) := A.returned (A.run w (A.g - A.P t A.g))

theorem norm_g : ‖A.g‖=1 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜:=ℂ) A.g
  rw [A.unit,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow] at h
  have e : ‖A.g‖^2=1 := Complex.ofReal_injective (h.symm.trans Complex.ofReal_one.symm)
  nlinarith [norm_nonneg A.g]

theorem return_prob (x : H) : A.returned x = ‖⟪A.g,x⟫_ℂ‖^2 := by
  rw [returned,outer,norm_smul,norm_g,mul_one]

theorem yes_amp (w : Word) : A.yes w = ‖A.amp w‖^2 := A.return_prob _

theorem no_amp (t : ℝ) (w : Word) :
    A.firstNo t w = ‖A.amp (t::w) - A.amp w‖^2 := by
  rw [firstNo,return_prob,no,norm_sub_rev]

end Detector

structure Test (A : Detector H) (B : Detector K) (m : ℕ) : Prop where
  yes : ∀ w : Word, w.length≤m → A.yes w = B.yes w
  no : ∀ t : ℝ, ∀ w : Word, w.length+1≤m → A.firstNo t w = B.firstNo t w

theorem test_iff : Test A B m ↔ Readings A.amp B.amp m := by
  constructor
  · intro e
    constructor
    · exact fun w hw => by simpa only [Detector.yes_amp] using e.yes w hw
    · intro w hw
      cases w with
      | nil => simp
      | cons t v => simpa only [Detector.no_amp,List.tail_cons] using e.no t v hw
  · intro h
    constructor
    · exact fun w hw => by simpa only [Detector.yes_amp] using h.yes w hw
    · exact fun t v hv => by simpa only [Detector.no_amp,List.tail_cons] using h.no (t::v) hv

/-- The two joint probabilities at every setting list are equivalent to the ordered
amplitudes through the same depth up to one simultaneous conjugation. -/
theorem experiment [FiniteDimensional ℂ H] (a : Regular A.amp m)
    (s : Fixed A.amp) (b : Varies B.amp m) :
    Test A B m ↔ Agree A.amp B.amp m ∨ Agree A.amp (fun w => conj (B.amp w)) m := by
  rw [test_iff]
  constructor
  · intro e
    obtain ⟨d,h⟩ := detection a s b e
    cases d with
    | false => exact .inl h
    | true => exact .inr h
  · rintro (h|h)
    · exact converse (g:=B.amp) (d:=false) h
    · exact converse (g:=B.amp) (d:=true) h

end ModularTime.ReturnTest

