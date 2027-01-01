import SplitConformalBase

/-! # Multiplication and finite sums of local increments -/
noncomputable section
namespace ADM.Split.FlatPair.Conformal
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open Cost (Nearby)
open scoped BigOperators Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {n : ℕ}


variable {s : Cell n} {x y u v : Raw n} {a b : E} {t : ℝ} {k l : ℕ}
variable {α : Type} [Fintype α] {e : α → E}

private theorem mixed_total (x : Raw n) (s : Cell n) (e : α → E) (u v : Raw n) :
    mixed s x (.total e) u v = ∑ i, mixed s x (e i) u v := by
  simp only [mixed, read_total, Finset.sum_add_distrib, Finset.sum_sub_distrib]

theorem Slope.total (h : ∀ i, Slope s x y t k (e i)) :
    Slope s x y t k (.total e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v hu hv
    rw [mixed_total]
    exact sum_eq_zero fun i _ => (h i).1 _ _ hu hv
  · intro u v hu hv
    rw [mixed_total]
    exact sum_eq_zero fun i _ => (h i).2.1 _ _ hu hv
  intro u hu
  simp only [read_total, ← Finset.sum_sub_distrib, Finset.mul_sum]
  exact sum_congr rfl fun i _ => (h i).2.2 _ hu

theorem Weight.total (h : ∀ i, Weight s x y t k (e i)) :
    Weight s x y t k (.total e) := by
  intro u v hu hv
  rw [mixed_total, mixed_total, Finset.mul_sum]
  exact sum_congr rfl fun i _ => h i _ _ hu hv

theorem Weight.add (ha : Weight s x y t k a) (hb : Weight s x y t k b) :
    Weight s x y t k (.add a b) := by
  intro u v hu hv
  have h (z : Raw n) : mixed s z (.add a b) u v = mixed s z a u v + mixed s z b u v := by
    simp only [mixed, read_add]
    ring
  rw [h, h, ha _ _ hu hv, hb _ _ hu hv, mul_add]

theorem Weight.sub (ha : Weight s x y t k a) (hb : Weight s x y t k b) :
    Weight s x y t k (.sub a b) := by
  intro u v hu hv
  have h (z : Raw n) : mixed s z (.sub a b) u v = mixed s z a u v - mixed s z b u v := by
    simp only [mixed, minus]
    ring
  rw [h, h, ha _ _ hu hv, hb _ _ hu hv, mul_sub]

private theorem affine_sum (h : Aff s x a) (hu : centered s u) (hv : centered s v) :
    read (x + (u+v)) s a = read (x+u) s a + read (x+v) s a - read x s a := by
  have he := h u v hu hv
  unfold mixed at he
  linear_combination he

private theorem affine_mul (ha : Aff s x a) (hb : Aff s x b)
    (hu : centered s u) (hv : centered s v) :
    mixed s x (.mul a b) u v =
      (read (x+u) s a - read x s a) * (read (x+v) s b - read x s b) +
      (read (x+v) s a - read x s a) * (read (x+u) s b - read x s b) := by
  simp only [mixed, read_mul, affine_sum ha hu hv, affine_sum hb hu hv]
  ring

theorem Slope.mul (ha : Slope s x y t k a) (hb : Slope s x y t l b) :
    Weight s x y t (k+l) (.mul a b) := by
  intro u v hu hv
  rw [affine_mul ha.1 hb.1 hu hv, affine_mul ha.2.1 hb.2.1 hu hv,
    ha.2.2 _ hu, ha.2.2 _ hv, hb.2.2 _ hu, hb.2.2 _ hv, pow_add]
  ring

/-- Every linear stencil has the same first increment at both backgrounds. -/
def AdditiveRead (n : ℕ) (e : E) : Prop :=
  ∀ (x y : Raw n) (s : Cell n), read (x+y) s e = read x s e + read y s e

theorem AdditiveRead.slope (ha : AdditiveRead n a) (s : Cell n) (x y : Raw n) (t : ℝ) :
    Slope s x y t 0 a := by
  have h (z : Raw n) : Aff s z a := by
    intro u v _ _
    simp only [mixed, ha _ _ _]
    ring
  refine ⟨h x, h y, ?_⟩
  intro u _
  rw [ha, ha, pow_zero]
  ring

theorem AdditiveRead.add (ha : AdditiveRead n a) (hb : AdditiveRead n b) :
    AdditiveRead n (.add a b) := by
  intro x y s
  simp only [read_add, ha _ _ _, hb _ _ _]
  ring

theorem AdditiveRead.sub (ha : AdditiveRead n a) (hb : AdditiveRead n b) :
    AdditiveRead n (.sub a b) := by
  intro x y s
  simp only [minus, ha _ _ _, hb _ _ _]
  ring

theorem AdditiveRead.half (ha : AdditiveRead n a) :
    AdditiveRead n (.mul (.coeff (ADM.half R)) a) := by
  intro x y s
  simp only [read_mul, read_half, ha _ _ _, mul_add]

theorem AdditiveRead.diff (ha : AdditiveRead n a) (i : I) (r : Radius) :
    AdditiveRead n (.step (.diff i r) a) := by
  intro x y s
  simp only [read_diff, ha _ _ _]
  ring

theorem AdditiveRead.letter (n : ℕ) (i : Slot × Bool) : AdditiveRead n (.field i) := by
  intro x y s
  rfl

#print axioms Slope.total
#print axioms Weight.total
#print axioms Weight.add
#print axioms Weight.sub
#print axioms Slope.mul
#print axioms AdditiveRead
#print axioms AdditiveRead.slope
#print axioms AdditiveRead.add
#print axioms AdditiveRead.sub
#print axioms AdditiveRead.half
#print axioms AdditiveRead.diff
#print axioms AdditiveRead.letter

end ADM.Split.FlatPair.Conformal
