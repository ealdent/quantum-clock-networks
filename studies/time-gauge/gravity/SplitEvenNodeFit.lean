import SplitEvenNodeBase
import SplitNodeShiftFit
import SplitRepairMixed

/-! The two possible signs of the displacement give the same separation from a normal. -/
noncomputable section
namespace ADM.Split.EvenNode
open SplitLimit TorusSpace SplitADM
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3000

open SplitWick Laplace

variable {n : ℕ}

private def FarEither (x y : Site n) := Far x y ∨ Far y x

private def Single (x : Site n) (l : List (Addr n Slot)) :=
  ∃ a, l = [a] ∧ a.2.2 = false ∧ FarEither x a.1

/-- A momentum and a metric at axial distance seven to nine in either direction. -/
def SeparatedPair (l : List (Addr n Slot)) :=
  ∃ a b, l = [a,b] ∧ a.2.2 = true ∧ b.2.2 = false ∧ (Far a.1 b.1 ∨ Far b.1 a.1)

private theorem far_either (x : Site n) {u v : Offset} (hu : u 0 = 8 ∨ u 0 = -8)
    (hv : short v) : FarEither x (x + rot n u + rot n v) := by
  rcases hu with h | h
  · exact Or.inl (moved_far x h hv)
  right
  unfold short at hv
  refine ⟨-(u 0 + v 0), by omega, by omega, ?_⟩
  simp only [Pi.add_apply, rot, Int.cast_neg, Int.cast_add]
  abel

variable {o : Near}

private theorem moved_fit (x : Site n) (ho : o.steps n 0 = 8 ∨ o.steps n 0 = -8)
    (i j : I) : Fits x (Single x) (movedBy o i j) := by
  apply fit_sym
  intro s
  have hz : rot n 0 = 0 := by funext a; simp [rot]
  have hf := far_either x (v := 0) ho (by simp [short])
  rw [hz, add_zero] at hf
  exact Fits.move o (Fits.field ⟨_, rfl, rfl, hf⟩)

private theorem movedD_fit (x : Site n) (ho : o.steps n 0 = 8 ∨ o.steps n 0 = -8)
    (k i j : I) : Fits x (Single x) (movedDBy o k i j) := by
  apply fit_sym
  intro s
  exact Fits.move o (Fits.step r1 k
    (Fits.field ⟨_, rfl, rfl, far_either x ho (arms_short n k).1⟩)
    (Fits.field ⟨_, rfl, rfl, far_either x ho (arms_short n k).2⟩))

private theorem coeff_diff {x : Site n} {e : E} (h : Fits x (Single x) e)
    (i : I) (f : R) : Fits x (Single x) (.mul e (.step (.diff i r1) (.coeff f))) :=
  h.mul (NodeShift.fit_coefficient_diff x i r1 f)
    (by rintro l _ hl rfl; simpa using hl)

theorem fit_directed (x : Site n) (ho : o.steps n 0 = 8 ∨ o.steps n 0 = -8)
    (X : Vec R) : Fits x SeparatedPair (directed o X) := by
  apply Fits.total
  intro i
  apply Fits.total
  intro j
  have hd : Fits x (Single x) (Expr.total fun k =>
      Expr.add (.add (.mul (.coeff (X k)) (movedDBy o k i j))
        (.mul (movedBy o k j) (.step (.diff i r1) (.coeff (X k)))))
      (.mul (movedBy o i k) (.step (.diff j r1) (.coeff (X k))))) :=
    Fits.total fun k => (((movedD_fit x ho k i j).coeff_left _).add
      (coeff_diff (moved_fit x ho k j) i _)).add (coeff_diff (moved_fit x ho i k) j _)
  refine (fit_p x i j).mul hd ?_
  rintro _ _ ⟨a, rfl, ha, rfl⟩ ⟨b, rfl, hb, hf⟩
  exact ⟨a, b, rfl, ha, hb, hf⟩

theorem fit_blend (x : Site n) (r : ℝ) (X : Vec R) : Fits x SeparatedPair (blend r X) :=
  ((fit_directed (o := eight) x (Or.inl rfl) X).coeff_left _).add
    ((fit_directed (o := backward) x (Or.inr rfl) X).coeff_left _)

theorem mixed_blend (n : ℕ) (r : ℝ) (X : Vec R) : (grid n (blend r X)).On MixedPair := by
  apply Block.On.scale
  apply Block.on_collect
  intro x _
  refine (fit_blend x r X).mono ?_
  rintro _ ⟨a, b, rfl, ha, hb, _⟩
  exact ⟨a, b, rfl, by rw [ha, hb]; decide⟩

#print axioms SeparatedPair
#print axioms fit_directed
#print axioms fit_blend
#print axioms mixed_blend

end ADM.Split.EvenNode
