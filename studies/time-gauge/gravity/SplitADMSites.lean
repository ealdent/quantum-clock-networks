import SplitFits
import SplitADMBase

/-! # Positions and momenta in all the elementary gravitational stencils -/
noncomputable section
namespace ADM.Split
open SplitLimit SplitWick Finset
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM TorusSpace
variable {n : ℕ} (x : Site n)

def Mom (x : Site n) (l : List (Addr n Slot)) :=
  ∃ a, l = [a] ∧ a.2.2 = true ∧ a.1 = x
def Distant (x : Site n) (l : List (Addr n Slot)) :=
  ∃ a, l = [a] ∧ a.2.2 = false ∧ Far x a.1

theorem fit_sym {J : List (Addr n Slot) → Prop} {L : E → E} {b : Bool}
    (h : ∀ s, Fits x J (L (.field (s,b)))) (i j : I) : Fits x J (symField L b i j) :=
  ((h (i,j)).add (h (j,i))).coeff_left _

theorem fit_q (i j : I) : Fits x (Frozen x) (q i j) := by
  apply fit_sym
  intro s
  exact Fits.field (Zone.unit rfl rfl)

theorem fit_p (i j : I) : Fits x (Mom x) (p i j) := by
  apply fit_sym
  intro s
  exact Fits.field ⟨_,rfl,rfl,rfl⟩

theorem fit_dq (r : Radius) (a i j : I) : Fits x (Layer (r.steps n) x) (dq r a i j) := by
  apply fit_sym
  intro s
  exact Fits.step r a (Fits.field (Zone.unit rfl (arm_ring _ _ x).1))
    (Fits.field (Zone.unit rfl (arm_ring _ _ x).2))

def short (u : Offset) := -1 ≤ u 0 ∧ u 0 ≤ 1

theorem arms_short (n : ℕ) (i : I) : short (arm i r1 n) ∧ short (-arm i r1 n) := by
  simp only [short,arm,Pi.neg_apply,r1,Radius.fixed]
  split <;> norm_num

theorem fit_ddq (a b i j : I) : Fits x (Potential x) (ddq a b i j) := by
  apply fit_sym
  intro s
  have h (u : Offset) (hu : short u) : Fits (x + rot n u) (Potential x)
      (.step (.diff b r1) (.field (s,false))) :=
    Fits.step r1 b (Fits.field (Zone.unit rfl (next_close x hu (arms_short n b).1)))
      (Fits.field (Zone.unit rfl (next_close x hu (arms_short n b).2)))
  exact Fits.step r1 a (h _ (arms_short n a).1) (h _ (arms_short n a).2)

theorem fit_moved (i j : I) : Fits x (Distant x) (moved i j) := by
  apply fit_sym
  intro s
  exact Fits.move eight (Fits.field ⟨_,rfl,rfl,8,by decide,by decide,rfl⟩)

theorem fit_movedD (a i j : I) : Fits x (Distant x) (movedD a i j) := by
  apply fit_sym
  intro s
  have h : eight.steps n 0 = 8 := rfl
  exact Fits.move eight (Fits.step r1 a
    (Fits.field ⟨_,rfl,rfl,moved_far x h (arms_short n a).1⟩)
    (Fits.field ⟨_,rfl,rfl,moved_far x h (arms_short n a).2⟩))

theorem fit_shift (n : ℕ) (X : Vec R) : Shift n (SplitADM.shift X) := by
  intro y
  apply Fits.total
  intro i
  apply Fits.total
  intro j
  have hd : Fits y (Distant y) (Expr.total fun k =>
      Expr.add (.add (.mul (.coeff (X k)) (movedD k i j))
        (.mul (moved k j) (.coeff (chart.d i (X k)))))
      (.mul (moved i k) (.coeff (chart.d j (X k))))) :=
    Fits.total fun k => (((fit_movedD y k i j).coeff_left _).add
      ((fit_moved y k j).coeff_right _)).add ((fit_moved y i k).coeff_right _)
  refine (fit_p y i j).mul (L:=ApartPair) hd ?_
  rintro _ _ ⟨a,rfl,ha,rfl⟩ ⟨b,rfl,hb,hf⟩
  exact ⟨a,b,rfl,ha,hb,hf⟩

#print axioms fit_sym
#print axioms fit_q
#print axioms fit_p
#print axioms fit_dq
#print axioms arms_short
#print axioms fit_ddq
#print axioms fit_moved
#print axioms fit_movedD
#print axioms fit_shift

end ADM.Split
