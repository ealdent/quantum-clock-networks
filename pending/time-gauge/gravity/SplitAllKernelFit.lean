import SplitAllKernelBase
import SplitEvenWickContact

/-! Support of individual displacement terms, without assumptions on radii. -/
noncomputable section
namespace ADM.Split.AllKernel
open SplitLimit TorusSpace Finset SplitADM
open Repeat (Raw Cell)
open EvenNode (directed)
open ShiftFlow (strain vary metricDir withMetric)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {ι κ : Type} {n : ℕ}

open EvenNode (movedBy movedDBy)
open EvenWick (Clear ClearPair)

private def Single (x : Site n) (o : Near) (l : List (Addr n Slot)) : Prop :=
  ∃ a v, l = [a] ∧ a.2.2 = false ∧ short v ∧ a.1 = x + rot n (o.steps n) + rot n v

/-- Each term is a momentum at the original site and a metric at the
displaced site with an optional first-difference arm. -/
def PairAt (x : Site n) (o : Near) (l : List (Addr n Slot)) : Prop :=
  ∃ a b v, l = [a,b] ∧ a.2.2 = true ∧ b.2.2 = false ∧ a.1 = x ∧ short v ∧
    b.1 = x + rot n (o.steps n) + rot n v

private theorem moved_fit (x : Site n) (o : Near) (i j : I) :
    Fits x (Single x o) (movedBy o i j) := by
  apply fit_sym
  intro s
  have hz : rot n 0 = 0 := by funext a; simp [rot]
  exact Fits.move o (Fits.field ⟨_, 0, rfl, rfl, by simp [short], by simp [hz]⟩)

private theorem diff_fit (x : Site n) (o : Near) (k i j : I) :
    Fits x (Single x o) (movedDBy o k i j) := by
  apply fit_sym
  intro s
  exact Fits.move o (Fits.step r1 k
    (Fits.field ⟨_, _, rfl, rfl, (arms_short n k).1, rfl⟩)
    (Fits.field ⟨_, _, rfl, rfl, (arms_short n k).2, rfl⟩))

private theorem coeff_diff {x : Site n} {o : Near} {e : E} (h : Fits x (Single x o) e)
    (i : I) (f : R) : Fits x (Single x o) (.mul e (.step (.diff i r1) (.coeff f))) :=
  h.mul (NodeShift.fit_coefficient_diff x i r1 f)
    (by rintro l _ hl rfl; simpa using hl)

theorem fit_directed (x : Site n) (o : Near) (X : Vec R) :
    Fits x (PairAt x o) (directed o X) := by
  apply Fits.total
  intro i
  apply Fits.total
  intro j
  have hd : Fits x (Single x o) (Expr.total fun k =>
      Expr.add (.add (.mul (.coeff (X k)) (movedDBy o k i j))
        (.mul (movedBy o k j) (.step (.diff i r1) (.coeff (X k)))))
      (.mul (movedBy o i k) (.step (.diff j r1) (.coeff (X k))))) :=
    Fits.total fun k => (((diff_fit x o k i j).coeff_left _).add
      (coeff_diff (moved_fit x o k j) i _)).add (coeff_diff (moved_fit x o i k) j _)
  refine (fit_p x i j).mul hd ?_
  rintro _ _ ⟨a, rfl, ha, hax⟩ ⟨b, v, rfl, hb, hv, hbx⟩
  exact ⟨a, b, v, rfl, ha, hb, hax, hv, hbx⟩

/-- Only nonzero weights need a placement certificate. -/
theorem fit_kernel (x : Site n) (S : Finset ι) (w : ι → ℝ) (o : ι → Near)
    (X : Vec R) {J : List (Addr n Slot) → Prop}
    (h : ∀ i ∈ S, w i ≠ 0 → ∀ l, PairAt x (o i) l → J l) :
    Fits x J (kernel S w o X) := by
  apply Fits.total
  intro i
  by_cases hi : w i = 0
  · rw [hi, map_zero]
    exact (Fits.zero _ (fun _ => False)).mul (fit_directed x (o i) X)
      (fun _ _ hf _ => hf.elim)
  exact ((fit_directed x (o i) X).mono (h i i.property hi)).coeff_left _

theorem mixed_kernel (n : ℕ) (S : Finset ι) (w : ι → ℝ) (o : ι → Near) (X : Vec R) :
    (grid n (kernel S w o X)).On MixedPair := by
  apply Block.On.scale
  apply Block.on_collect
  intro x _
  apply fit_kernel
  rintro _ _ _ _ ⟨a, b, _, rfl, ha, hb, _⟩
  exact ⟨a, b, rfl, by rw [ha, hb]; decide⟩

def Placement (n : ℕ) (S : Finset ι) (w : ι → ℝ) (o : ι → Near) : Prop :=
  ∀ i ∈ S, w i ≠ 0 → Clear n ((o i).steps n)

theorem clear_kernel {S : Finset ι} {w : ι → ℝ} {o : ι → Near}
    (h : Placement n S w o) (X : Vec R) (x : Site n) :
    (expand n (kernel S w o X) x).On ClearPair := by
  apply fit_kernel
  rintro i hi hw _ ⟨a, b, v, rfl, _, _, ha, hv, hb⟩
  exact ⟨a, b, _, v, rfl, h i hi hw, hv, by rw [ha, hb]⟩

#print axioms PairAt
#print axioms fit_directed
#print axioms fit_kernel
#print axioms mixed_kernel
#print axioms Placement
#print axioms clear_kernel

end ADM.Split.AllKernel
