import Formal.ClockInterveneLinear
import Formal.ClockInterveneBestTolerance

/-! Randomness independent of the controls can change the whole stationary source between trials. Charge hidden dimension per draw. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Pattern
namespace Budget
open scoped Classical
open Bridge Harmonics
variable {m d l : ℕ}
/-- One physical implementation with hidden dimension at most d,
fixed binary comparisons and an isometric conserving meter delivery.
Only the shared-setting yes/yes probabilities are constrained here. -/
def source (m d : ℕ) [NeZero m] (p : ℕ → ℝ) :=
  ∃ (X Z D : Type) (_ : Fintype X) (_ : Fintype Z) (_ : Fintype D)
    (E G : X → ℝ) (R : Z → ℝ) (r : Table (Port m × X × Z))
    (V : Send (X × Z) (Port m) D) (L : D → ℝ),
      Fintype.card Z ≤ d ∧ State r ∧ Invariant (sumLaw (P + Q) (sumLaw (E + G) R)) r ∧
      Isometry V ∧ Conserves (sumLaw (E + G) R) F L V ∧
      ∀ n : ℕ, (response m).output
        (emit (Bridge.first P Q E G (tick m) r (Fin.last n,Fin.last n)) V) (true,true) = p n

def lottery (m d : ℕ) [NeZero m] (p : ℕ → ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (w : I → ℝ) (q : I → ℕ → ℝ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, source m d (q i)) ∧
    p = fun n => ∑ i, w i * q i n

variable [NeZero m] {p : ℕ → ℝ}

theorem single (a : source m d p) : lottery m d p :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => p,fun _ => zero_le_one,by simp,
    fun _ => a,by simp⟩

theorem restriction (h : source m d p) : inequality m d p := by
  obtain ⟨X,Z,D,a,b,c,E,G,R,r,V,L,u,s,t,v,_,e⟩ := h
  obtain ⟨σ,W,i,j,k,f⟩ := pull_event P Q E G R (tick m) s t v (response m) (true,true)
  have g : Harmonics.chance (sumLaw P E) (sumLaw Q G) (tick m) σ W = p := by
    funext n
    exact (f _ (Fin.last n)).trans (e n)
  rw [← g]
  exact fixed_input _ _ R _ i j k.yes u _

theorem lower (k : d < m) (h : lottery m d p) {δ : ℝ}
    (u : agrees m p δ) : threshold m d ≤ δ := by
  obtain ⟨I,b,w,q,y,_,r,rfl⟩ := h
  exact obstruction k (mix w q y (fun i => restriction (r i))) u

theorem ideal (n : ℕ) :
    proposed m (Fin.last n,Fin.last n) (true,true) =
      if m ∣ n then peak m else 0 := by
  rw [on_diagonal]
  rfl
end Budget
end Pattern
end Decision

end ClockNetwork.Intervene.Visibility
