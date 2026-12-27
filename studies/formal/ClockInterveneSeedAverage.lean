import Formal.ClockInterveneFreshDeferred

/-! A finite common random time shift implements exact total-energy pinching, including arbitrary incommensurate energies. The same list works for all initial states. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
open scoped Classical
variable {A B C D : Type}
namespace Seed
open Internal Bridge
variable {I J O : Type} {m : ℕ}
theorem half_turn : Pulse.wave 2 = -1 := by
  rw [Pulse.wave,show (Real.pi/2:ℂ) * Complex.I * ↑(2:ℝ) = Real.pi*Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

def erases [Fintype I] (t : I → ℝ) (g : ℝ) :=
  ∑ i, Pulse.wave (t i * g) = 0

theorem flip_sign [Fintype I] {t : I → ℝ} {g : ℝ} (h : erases t g) :
    erases t (-g) := by
  have s (i : I) : Pulse.wave (t i * -g) = conj (Pulse.wave (t i * g)) := by
    rw [show t i * -g = 0 - t i * g by ring,← ratio]
    simp [Pulse.wave]
  simp only [erases,s,← map_sum,show ∑ i, Pulse.wave (t i * g) = 0 from h,map_zero]

/-- Each additional gap requires at most a fair random half-turn.
The time parameter is in units in which one full turn is four. -/
theorem list_of_shifts (G : Finset ℝ) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (t : I → ℝ),
      Fintype.card I = 2^G.card ∧ ∀ g ∈ G, g ≠ 0 → erases t g := by
  induction G using Finset.induction_on with
  | empty => exact ⟨Unit,inferInstance,inferInstance,fun _ => 0,by simp,by simp⟩
  | @insert x G hx ih =>
    obtain ⟨I,c,j,t,b,f⟩ := ih
    refine ⟨I × Bool,inferInstance,inferInstance,
      fun i => t i.1 + if i.2 then 2/x else 0,by simp [b,hx,pow_succ],?_⟩
    intro g e ne
    have a : ∑ i, Pulse.wave ((t i + 2/x) * g) =
        (∑ i, Pulse.wave (t i*g)) * Pulse.wave (2/x*g) := by
      simp only [sum_mul,add_mul,Pulse.wave_add]
    simp only [erases,Fintype.sum_prod_type,Fintype.sum_bool,if_true,Bool.false_eq_true,
      if_false,add_zero,sum_add_distrib,a]
    rcases mem_insert.mp e with rfl|u
    · rw [div_mul_cancel₀ _ ne,half_turn]
      ring
    have z : ∑ i, Pulse.wave (t i * g) = 0 := f g u ne
    rw [z,zero_mul,add_zero]

variable [Fintype A]
def gaps (H : A → ℝ) :=
  (univ : Finset (A × A)).image (fun z => |H z.1 - H z.2|) |>.erase 0

theorem all_gaps (H : A → ℝ) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (t : I → ℝ),
      Fintype.card I = 2^(gaps H).card ∧
      ∀ x y, H x ≠ H y → erases t (H x - H y) := by
  obtain ⟨I,i,n,t,b,h⟩ := list_of_shifts (gaps H)
  refine ⟨I,i,n,t,b,fun x y a => ?_⟩
  have w : |H x - H y| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr a)
  have e := h |H x - H y| (mem_erase.mpr ⟨w,mem_image.mpr ⟨(x,y),mem_univ _,rfl⟩⟩) w
  rcases le_total 0 (H x - H y) with r|r
  · rwa [abs_of_nonneg r] at e
  rw [abs_of_nonpos r] at e
  simpa only [neg_neg] using flip_sign e
end Seed
end Decision

end ClockNetwork.Intervene.Visibility
