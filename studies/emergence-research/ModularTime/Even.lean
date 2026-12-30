import ModularTime.Thin

/-! A continuous clock on the real line with translation-invariant
distances. Exact periods and arbitrarily close returns are allowed. -/
namespace ModularTime.Ruler
open Set Filter Topology Metric
noncomputable section
variable {X : Type*} [MetricSpace X] {f g : ℝ → X}

structure Dial (f : ℝ → X) : Prop where
  cont : Continuous f
  move : ∀ t s r, dist (f (t+r)) (f (s+r)) = dist (f t) (f s)
  live : ∃ x, f x ≠ f 0

theorem Dial.slide (p : Dial f) {a b : ℝ} (e : f a = f b) (r : ℝ) :
    f (a+r) = f (b+r) := by
  rw [← dist_eq_zero,p.move,e,dist_self]

theorem Dial.sub (p : Dial f) (t s : ℝ) :
    dist (f (t-s)) (f 0) = dist (f t) (f s) := by
  rw [← p.move _ _ s,sub_add_cancel,zero_add]

theorem Dial.translate (p : Dial f) (t s a b : ℝ) (e : f (t-s) = f (a-b)) :
    f (s+(a-b)) = f t := by
  have k := p.slide e.symm s
  rwa [sub_add_cancel,add_comm (a-b)] at k

theorem Dial.period (p : Dial f) (s t : ℝ) : f s = f t ↔ f (s-t) = f 0 := by
  rw [← dist_eq_zero,← dist_eq_zero (x := f (s-t)),p.sub]

def periods (p : Dial f) : AddSubgroup ℝ where
  carrier := {t | f t = f 0}
  zero_mem' := rfl
  add_mem' := by
    intro a b u v
    change f (a+b) = f 0
    exact (p.slide u b).trans (by rw [zero_add];exact v)
  neg_mem' := by
    intro a k
    have q := p.slide (show f a = f 0 from k) (-a)
    rw [add_neg_cancel,zero_add] at q
    exact q.symm

theorem Dial.gap (p : Dial f) : ∃ d : ℝ, 0 < d ∧ ∀ s t, |s-t| ≤ d → f s = f t → s = t := by
  have a : ¬ Dense (periods p : Set ℝ) := by
    intro all
    obtain ⟨x,u⟩ := p.live
    exact u (show x ∈ {t | f t = f 0} from
      (isClosed_eq p.cont continuous_const).closure_subset (all x))
  have k := mt (periods p).dense_of_not_isolated_zero a
  push Not at k
  obtain ⟨ε,pos,e⟩ := k
  refine ⟨ε/2,by positivity,fun s t h m => ?_⟩
  rcases lt_trichotomy s t with u|u|u
  · exact (e (t-s) ((p.period _ _).mp m.symm)
      ⟨by linarith,by linarith [(abs_le.mp h).1]⟩).elim
  · exact u
  exact (e (s-t) ((p.period _ _).mp m) ⟨by linarith,by linarith [(abs_le.mp h).2]⟩).elim

def segment (d : ℝ) (n : ℤ) := Icc (n*d) (n*d+d)

theorem tile {d : ℝ} (h : 0 < d) (t : ℝ) : ∃ n : ℤ, t ∈ segment d n := by
  refine ⟨⌊t/d⌋,(le_div_iff₀ h).mp (Int.floor_le _),?_⟩
  linarith [(div_lt_iff₀ h).mp (Int.lt_floor_add_one (t/d))]

theorem diameter {d : ℝ} {n : ℤ} {x y : ℝ} (a : x ∈ segment d n)
    (b : y ∈ segment d n) : |x-y| ≤ d := by
  rw [abs_le]
  constructor <;> linarith [a.1,a.2,b.1,b.2]

end
end ModularTime.Ruler
