import Formal.ClockInterveneFrontierSource

/-! The common time average of the two input sources is a sum of unnormalized rank-one states, one per distinct local energy. All multiplicities are retained. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Frontier
open Decision Decision.Internal
open scoped Classical
variable {A B X Y I J : Type}
variable [Fintype X]

def band (G : X → ℝ) (s : ℝ) := univ.filter fun i => G i = s
def spectrum (G : X → ℝ) := univ.image G
def count (G : X → ℝ) (s : ℝ) : ℝ := (band G s).card

theorem mem (G : X → ℝ) (s : ℝ) (i : X) : i ∈ band G s ↔ G i = s := by simp [band]

theorem member (G : X → ℝ) (x : X) : G x ∈ spectrum G := mem_image_of_mem _ (mem_univ x)

theorem count_pos (G : X → ℝ) {s : ℝ} (h : s ∈ spectrum G) : 0 < count G s := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp h
  have t : 0 < (band G (G x)).card := card_pos.mpr ⟨x,(mem _ _ _).mpr rfl⟩
  unfold count
  exact_mod_cast t

def sector (G : X → ℝ) (s : ℝ) (i : Duo X) : ℂ :=
  if i.1 = i.2 ∧ G i.1 = s then 1 else 0

def component (G : X → ℝ) (s : ℝ) := outer (sector G s)

omit [Fintype X] in
theorem positive (G : X → ℝ) (s : ℝ) : Positive (component G s) :=
  ⟨Unit,inferInstance,fun i _ => sector G s i,by simp [component,outer]⟩

theorem size (G : X → ℝ) (s : ℝ) : (total (component G s)).re = count G s := by
  have v (x y : X) : (component G s (x,y) (x,y)).re =
      if y = x then if G x = s then (1:ℝ) else 0 else 0 := by
    by_cases a : y = x
    · by_cases b : G x = s <;> simp [component,outer,sector,a,b]
    simp [component,outer,sector,a,Ne.symm a]
  simp only [total,re_sum,Fintype.sum_prod_type,v,sum_ite_eq',mem_univ,if_true]
  simp [count,band]

theorem common (G : X → ℝ) (i j : Duo X) :
    cut (first G) (signal X) i j =
      (Fintype.card X:ℂ)⁻¹ * ∑ s ∈ spectrum G, component G s i j := by
  rw [sum_eq_single_of_mem (G i.1) (member _ _)]
  · rw [cut,coordinate]
    by_cases a : i.1 = i.2
    · by_cases b : j.1 = j.2
      · have z : first G i = first G j ↔ G j.1 = G i.1 := by
          simp only [first,sumLaw,← a,← b]
          constructor <;> intro h <;> linarith
        by_cases e : G j.1 = G i.1 <;> simp [component,outer,sector,z,e,← a,← b]
      simp [component,outer,sector,b]
    simp [component,outer,sector,a]
  intro a _ h
  simp [component,outer,sector,Ne.symm h]

end Frontier

end ClockNetwork.Intervene.Visibility
