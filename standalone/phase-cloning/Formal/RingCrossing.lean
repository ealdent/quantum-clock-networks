import Formal.RingLimit

/-!
Between successive local operations the full test array lies on a line
segment of realizable product effects. Crossing a very small *fixed*
reference weight on this segment would contradict RingTensor.forbidden.
No conditioning on an event of vanishing mass occurs.
-/
noncomputable section
namespace RingCrossing
open RingLimit RingRows RingTensor

def frozen (m : Mode) (E : Tests) : Grid ℝ := fun x y => E (x,y) (ref m)

/-- Structural properties of an individual product effect. -/
structure Physical (m : Mode) (E : Tests) : Prop where
  left_bound : E left left * E right right ≤ frozen m E 0 0
  right_bound : E left left * E right right ≤ frozen m E 3 3
  bounded : ∀ x y, frozen m E x y ≤ 1
  factors : One (frozen m E) ∨ Two (frozen m E)

def mix (t x y : ℝ) := (1-t)*x + t*y
def blend (t : ℝ) (E F : Tests) : Tests := fun z w => mix t (E z w) (F z w)

def LocalStep (m : Mode) (E F : Tests) := ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Physical m (blend t E F)

structure Safe (m : Mode) (η τ : ℝ) (E : Tests) : Prop where
  a : η ≤ E left left
  b : η ≤ E right right
  tight : ∀ z ∈ middle, |E z (ref m) - q m E| ≤ τ

theorem mix_le {x y u v t : ℝ} (h : x ≤ u) (k : y ≤ v) (t₀ : 0 ≤ t) (t₁ : t ≤ 1) :
    mix t x y ≤ mix t u v :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr t₁))
    (mul_le_mul_of_nonneg_left k t₀)

theorem mix_const (t c : ℝ) : mix t c c = c := by unfold mix; ring

theorem mix_sub (t x y u v : ℝ) : mix t x y - mix t u v = mix t (x-u) (y-v) := by
  unfold mix
  ring

theorem Safe.blend {m : Mode} {η τ : ℝ} {E F : Tests} (h : Safe m η τ E) (k : Safe m η τ F)
    {t : ℝ} (t₀ : 0 ≤ t) (t₁ : t ≤ 1) : Safe m η τ (blend t E F) := by
  refine ⟨(mix_const t η).symm.trans_le (mix_le h.a k.a t₀ t₁),
    (mix_const t η).symm.trans_le (mix_le h.b k.b t₀ t₁), ?_⟩
  intro z hz
  change |mix t (E z (ref m)) (F z (ref m)) - mix t (q m E) (q m F)| ≤ τ
  rw [mix_sub, abs_le]
  obtain ⟨a,b⟩ := abs_le.mp (h.tight z hz)
  obtain ⟨c,d⟩ := abs_le.mp (k.tight z hz)
  exact ⟨(mix_const t (-τ)).symm.trans_le (mix_le a c t₀ t₁),
    (mix_le b d t₀ t₁).trans_eq (mix_const t τ)⟩

theorem interpolate {x y r : ℝ} (a : r ≤ x) (b : y < r) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ mix t x y = r := by
  have pos : 0 < x-y := by linarith
  refine ⟨(x-r)/(x-y), div_nonneg (sub_nonneg.mpr a) pos.le,
    (div_le_one pos).mpr (by linarith), ?_⟩
  unfold mix
  field_simp
  ring

/-- A cut is fixed by the completely mixed reference law at the root.
Its constants do not depend on a protocol. -/
structure Cut (r : ℝ) where
  η : ℝ
  b : ℝ
  t : ℝ
  positive : 0 < η
  reserve : 4*η ≤ r
  bright : 0 < b
  unit : b ≤ 1
  live : 0 < t
  small : 4096*t < b^2
  sides : 64*b^2 ≤ η^2
  start : 128*t^2 ≤ r

def choose (r : ℝ) (hr : 0 < r) (cap : r ≤ 1) : Cut r := by
  let η := r / 16
  let b := η / 8
  let t := b^2 / 8192
  have hb : 0 < b := by unfold b η; positivity
  have hb' : b ≤ 1 := by unfold b η; linarith
  have ht : 0 < t := by unfold t; positivity
  have small : 4096*t < b^2 := by unfold t; nlinarith
  refine ⟨η, b, t, by unfold η; positivity, by unfold η; linarith, hb, hb', ht,
    small, by unfold b; linarith, ?_⟩
  have d : 4096*t < b := by nlinarith
  have lt : t < 1 := by linarith
  have le : b ≤ r := by unfold b η; linarith
  nlinarith

namespace Cut
variable {r : ℝ} (c : Cut r)

def level := 128*c.t^2
def width := 64*c.t^2

theorem level_pos : 0 < c.level := by unfold level; have := c.live; positivity
theorem width_pos : 0 < c.width := by unfold width; have := c.live; positivity

theorem impossible {m : Mode} {E : Tests} (p : Physical m E)
    (s : Safe m c.η c.width E) (hit : q m E = c.level) : False := by
  have h := (c.sides.trans_eq (pow_two c.η)).trans
    (mul_le_mul s.a s.b c.positive.le (c.positive.le.trans s.a))
  refine forbidden ⟨c.bright,c.unit,c.live,c.small,h.trans p.left_bound,h.trans p.right_bound,
    p.bounded,?_⟩ p.factors
  intro x y o
  have d := abs_le.mp (s.tight (x,y) (mem_middle.mpr o))
  rw [hit] at d
  unfold level width at d
  unfold frozen
  constructor <;> linarith only [d.1,d.2,sq_nonneg c.t]

/-- In particular, a large single jump across the threshold is impossible. -/
theorem no_jump {m : Mode} {E F : Tests} (step : LocalStep m E F)
    (s : Safe m c.η c.width E) (u : Safe m c.η c.width F)
    (high : c.level ≤ q m E) : c.level ≤ q m F := by
  by_contra! low
  obtain ⟨t,t₀,t₁,hit⟩ := interpolate high low
  exact c.impossible (step t t₀ t₁) (s.blend u t₀ t₁) hit

end Cut
end RingCrossing
