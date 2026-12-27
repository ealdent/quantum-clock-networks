import Formal.ClockInterveneApparatus

/-! Minimum hidden dimension for an exact fit on a grid. One source and one channel must reproduce all answers for all questions at this grid size. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Decision
namespace Bridge
open scoped Classical
variable {A B C D M X Y Z : Type} {m : ℕ}
variable {O : Type} [Fintype A] [Fintype B] [Fintype O]
variable (P Q : A → ℝ) {t : ℝ} (F : B → ℝ) (T : Detector (A × B) O)

def law (ρ : Table A) (τ : Table B) (t : ℝ) (q : Question m) :=
  T.output (bench P Q t ρ τ q)

theorem enough [NeZero m] {ρ : Table A} {τ : Table B} (s : State ρ) (u : State τ)
    (v : conserving (sumLaw (P + Q) F) T) (a : t ≠ 0) (g : periodic (P + Q) t m ρ)
    {k : ℕ} (b : m ≤ k) : fits P Q t F T (law P Q T ρ τ t (m := m)) k := by
  obtain ⟨f,c⟩ := choose_register _ a g
  obtain ⟨r,U,j,V,L,y,z,i,w,x⟩ := stationary_copy P Q F t s u _ _ c
  refine ⟨_,Fin m,U,_,_,j,link (P + Q) (Ladder.level t) f,0,
    fun i => -Ladder.level t i,r,V,L,by simpa using b,y,?_,i,?_,?_⟩
  · rw [add_zero]
    exact z
  · rw [add_zero]
    exact w
  intro q
  have l := (x m q).2
  rw [timing] at l
  funext o
  simp only [law,Detector.output,first,Pi.zero_apply,add_zero]
  exact congrArg Complex.re (l _ (v o))

theorem required (t : ℝ) (p : Question m → O → ℝ) {k : ℕ}
    (e : fits P Q t F T p k) (z : capacity m (m-1) < score difference p p) :
    m ≤ k := by
  obtain ⟨X,Z,D,_,_,_,E,G,R,r,V,L,h,b,g,i,_,f⟩ := e
  have u := bound P Q E G R t b g i T p
  simp_rw [f] at u
  by_contra y
  have a : m - (m-1) ≤ m - Fintype.card Z := by omega
  have c : capacity m (Fintype.card Z) ≤ capacity m (m-1) := by
    unfold capacity
    apply div_le_div_of_nonneg_right _ (by positivity)
    gcongr
  exact (not_lt.mpr (u.trans c)) z

theorem exact_dimension [NeZero m] {ρ : Table A} {τ : Table B} (s : State ρ) (u : State τ)
    (v : conserving (sumLaw (P + Q) F) T) (a : t ≠ 0) (g : periodic (P + Q) t m ρ)
    (z : let p := law P Q T ρ τ t (m := m)
         capacity m (m-1) < score difference p p) (k : ℕ) :
    fits P Q t F T (law P Q T ρ τ t (m := m)) k ↔ m ≤ k :=
  ⟨fun e => required _ _ _ _ t _ e z,enough P Q F T s u v a g⟩
end Bridge
end Decision

end ClockNetwork.Intervene.Visibility
