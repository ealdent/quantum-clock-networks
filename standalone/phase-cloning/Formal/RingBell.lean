import Formal.RingGram
import Formal.RingCrossing

/-!
Physical product-effect tests. A and C use two-dimensional Bell legs.
For a single Bell pair C denotes the other laboratory and B is unused.
For two pairs B has two legs and sees the common bit y. The satellite
blocks are scalar because they have no share of either assisting pair.
-/
noncomputable section
namespace RingBell
open RingTensor RingRows RingGram RingCrossing RingCorners
open Matrix
open scoped ComplexOrder MatrixOrder

abbrev EndBlocks := Four → Mat Bit
abbrev HubBlocks := Bit → Mat Legs
abbrev Data := EndBlocks × EndBlocks × HubBlocks × Block ℝ × Block ℝ
def A (s : Data) := s.1
def C (s : Data) := s.2.1
def B (s : Data) := s.2.2.1
def P (s : Data) := s.2.2.2.1
def Q (s : Data) := s.2.2.2.2

def hub (m : Mode) (s : Data) (x y : Four) : ℝ :=
  match m with
  | .single => bell (A s x) (C s y)
  | .double => bell (tensor (A s (pair (hi y) (hi x))) (C s (pair (hi y) (lo x)))) (B s (lo y))

def born (m : Mode) (s : Data) := tests m (hub m s) (P s) (Q s)

structure Valid (s : Data) : Prop where
  a : ∀ x, BlockOK (A s x)
  c : ∀ x, BlockOK (C s x)
  b : ∀ y, BlockOK (B s y)
  p : ∀ i j, 0 ≤ P s i j ∧ P s i j ≤ 1
  q : ∀ i j, 0 ≤ Q s i j ∧ Q s i j ≤ 1

theorem hub_ok {s : Data} (v : Valid s) (m : Mode) (x y : Four) :
    0 ≤ hub m s x y ∧ hub m s x y ≤ 1 := by
  cases m
  · exact bell_bounds (v.a _) (v.c _)
  · exact bell_bounds (tensor_ok (v.a _) (v.c _)) (v.b _)

theorem unit_product {x y : ℝ} (a : 0 ≤ x ∧ x ≤ 1) (b : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ x*y ∧ x*y ≤ 1 :=
  ⟨mul_nonneg a.1 b.1, (mul_le_of_le_one_right a.1 b.2).trans a.2⟩

theorem born_ok {s : Data} (v : Valid s) (m : Mode) (z w : Cell) :
    0 ≤ born m s z w ∧ born m s z w ≤ 1 :=
  unit_product (unit_product (hub_ok v m z.1 z.2) (v.p _ _)) (v.q _ _)

theorem left_value (m : Mode) (s : Data) :
    born m s left left = hub m s 0 0 * P s 0 0 * Q s 0 0 := by cases m <;> rfl

theorem right_value (m : Mode) (s : Data) :
    born m s right right = hub m s 3 3 * P s 1 1 * Q s 1 1 := by cases m <;> rfl

theorem left_ref (m : Mode) (s : Data) (x y : Four) :
    frozen m (born m s) x y = hub m s x y * P s 0 0 *
      (match m with | .single => Q s 1 1 | .double => Q s 0 0) := by
  cases m <;> rfl

theorem floor_aux {g h p q u v w : ℝ}
    (hg : 0 ≤ g ∧ g ≤ 1) (hh : 0 ≤ h ∧ h ≤ 1)
    (hp : 0 ≤ p ∧ p ≤ 1) (hq : 0 ≤ q ∧ q ≤ 1)
    (hu : 0 ≤ u ∧ u ≤ 1) (hv : 0 ≤ v ∧ v ≤ 1)
    (choice : w = v ∨ w = q) :
    (g*p*q)*(h*u*v) ≤ g*p*w ∧ (g*p*q)*(h*u*v) ≤ h*p*w := by
  rcases choice with rfl | rfl
  · constructor
    · rw [show g*p*q*(h*u*w) = g*p*w*(q*h*u) by ring]
      exact mul_le_of_le_one_right (unit_product (unit_product hg hp) hv).1
        (unit_product (unit_product hq hh) hu).2
    · rw [show g*p*q*(h*u*w) = h*p*w*(g*q*u) by ring]
      exact mul_le_of_le_one_right (unit_product (unit_product hh hp) hv).1
        (unit_product (unit_product hg hq) hu).2
  · constructor
    · exact mul_le_of_le_one_right (unit_product (unit_product hg hp) hq).1
        (unit_product (unit_product hh hu) hv).2
    · rw [show g*p*w*(h*u*v) = h*p*w*(g*u*v) by ring]
      exact mul_le_of_le_one_right (unit_product (unit_product hh hp) hq).1
        (unit_product (unit_product hg hu) hv).2

theorem floors {s : Data} (v : Valid s) (m : Mode) :
    born m s left left * born m s right right ≤ frozen m (born m s) 0 0 ∧
    born m s left left * born m s right right ≤ frozen m (born m s) 3 3 := by
  rw [left_value, right_value, left_ref, left_ref]
  exact floor_aux (hub_ok v m _ _) (hub_ok v m _ _) (v.p _ _) (v.q _ _) (v.p _ _) (v.q _ _)
    (by cases m; exact Or.inl rfl; exact Or.inr rfl)

theorem one_gram (U V : Four → Mat Bit) {p : ℝ} (hp : 0 ≤ p) :
    One (fun x y => bell (gram (U x)) (gram (V y)) * p) := by
  let d : ℂ := ↑(Real.sqrt (p / Fintype.card Bit))
  refine ⟨fun x i j => U x i j, fun y i j => V y i j * d, ?_⟩
  intro x y
  dsimp only
  rw [bell_scaled _ _ hp]
  congr 1
  funext ij
  simp only [amplitude, Fin.sum_univ_two, RingTensor.dot, d]
  ring

theorem two_gram (U V : Four → Mat Bit) (W : Bit → Mat Legs) {p : ℝ} (hp : 0 ≤ p) :
    Two (fun x y => bell
      (tensor (gram (U (pair (hi y) (hi x)))) (gram (V (pair (hi y) (lo x)))))
      (gram (W (lo y))) * p) := by
  let d : ℂ := ↑(Real.sqrt (p / Fintype.card Legs))
  refine ⟨fun i a j k => U (pair i a) j k, fun i a j k => V (pair i a) j k,
    fun y l j k => W y l (j,k) * d, ?_⟩
  intro x y
  dsimp only
  rw [tensor_gram, bell_scaled _ _ hp]
  unfold RingTensor.sq
  simp only [Fintype.sum_prod_type, amplitude, tensor, of_apply, bil, Finset.sum_mul, d]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem physical {s : Data} (v : Valid s) (m : Mode) : Physical m (born m s) := by
  refine ⟨(floors v m).1, (floors v m).2, (fun _ _ => (born_ok v m _ _).2), ?_⟩
  choose U ea using (fun x => factor (v.a x).positive)
  choose V ec using (fun x => factor (v.c x).positive)
  choose W eb using (fun y => factor (v.b y).positive)
  cases m
  · left
    have h : frozen .single (born .single s) =
        fun x y => bell (gram (U x)) (gram (V y)) * (P s 0 0 * Q s 1 1) := by
      funext x y
      rw [left_ref, hub, ea, ec, mul_assoc]
    rw [h]
    exact one_gram _ _ (mul_nonneg (v.p _ _).1 (v.q _ _).1)
  · right
    have h : frozen .double (born .double s) =
        fun x y => bell (tensor (gram (U (pair (hi y) (hi x))))
          (gram (V (pair (hi y) (lo x))))) (gram (W (lo y))) * (P s 0 0 * Q s 0 0) := by
      funext x y
      rw [left_ref, hub, ea, ec, eb, mul_assoc]
    rw [h]
    exact two_gram _ _ _ (mul_nonneg (v.p _ _).1 (v.q _ _).1)

end RingBell
