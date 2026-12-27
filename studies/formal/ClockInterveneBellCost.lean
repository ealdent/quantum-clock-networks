import Formal.ClockIntervenePhaseCost
import Formal.ClockInterveneBellLine

/-! A concrete threshold theorem at every number of settings for two independent Bell sources with a unit energy gap. The tested comparisons are local and fixed across all questions. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Bridge
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
open Collective.BellLine

def bellLaw := config 1 1
def upper : Lab Bool Bool Bool Bool := ((true,false),(true,false))
def lower : Lab Bool Bool Bool Bool := ((false,true),(false,true))

theorem matched : bellLaw.transition source source upper lower := by
  norm_num [bellLaw,config,Laws.transition,Laws.sameLocal,Laws.firstSite,Laws.secondSite,
    Laws.clocks,sumLaw,upper,lower,levels,order,source,pairDM,outer,bell,sgn,scale_real,scale_sq]

theorem spacing : gap bellLaw upper lower = 2 := by
  norm_num [gap,bellLaw,config,Laws.clocks,sumLaw,upper,lower,levels,order]

theorem roots (m : ℕ) : periodic bellLaw.clocks (step m 2) m source := by
  rintro ⟨a,b⟩ j h
  cases a <;> cases b
  · exact ⟨0,by simp [bellLaw,config,Laws.clocks,sumLaw,levels,Ladder.mode,Pulse.wave]⟩
  · simp [source,pairDM,outer,bell] at h
  · simp [source,pairDM,outer,bell] at h
  refine ⟨1,?_⟩
  simp [bellLaw,config,Laws.clocks,sumLaw,levels,Ladder.mode,step]
  congr 1
  ring

theorem bell_dimension :
    ∃ T : Schedule bellLaw, ∀ m : ℕ, 1 < m →
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        (let p := predicted bellLaw source source (step m 2) T m n
         1 - 1/((m:ℝ)*m) < score difference p p) ∧
        ∀ k : ℕ, explains bellLaw source source (step m 2) T m n k ↔ m ≤ k := by
  obtain ⟨T,w⟩ := eventually_exact _ Collective.BellLine.normalized
    Collective.BellLine.normalized matched
  rw [spacing] at w
  exact ⟨T,fun m a => w m a (roots m)⟩
end Bridge
end Decision

end ClockNetwork.Intervene.Visibility
