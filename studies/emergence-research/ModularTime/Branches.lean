import ModularTime.Triod

namespace ModularTime.Epoch
open Set
noncomputable section

open Function Equiv Filter Topology Ruler
variable {X : Type*} [MetricSpace X] {f g h : ℝ → X} {a b : ℝ}

structure Arm (x : X) (g : ℝ → X) : Prop where
  cont : Continuous g
  start : g 0 = x
  leaves : ∀ t : ℝ, 0 < t → t ≤ 1 → g t ≠ x

/-- No three outgoing paths meet only at the centre. -/
def NoFork (X : Type*) [MetricSpace X] : Prop :=
  ∀ (x : X) (l r k : ℝ → X), Arm x l → Arm x r → Arm x k →
    Separate l r x → Separate l k x → Separate r k x → False

theorem no_fork (d : Dial f) (s : Surjective f) : NoFork X := by
  intro x l r k u v w
  obtain ⟨y,rfl⟩ := s x
  have make {m : ℝ → X} (z : Arm (f y) m) : Prong f y m :=
    ⟨z.cont,fun _ _ => s _,z.start.symm,z.leaves⟩
  exact no_triod d (make u) (make v) (make w)

def stretch (a b t : ℝ) := a+t*(b-a)

theorem stretch_between (h : a ≤ b) {s : ℝ} (m : s ∈ Icc (0:ℝ) 1) :
    stretch a b s ∈ Icc a b ∧ stretch b a s ∈ Icc a b := by
  unfold stretch
  constructor <;> constructor <;> nlinarith [m.1,m.2]

theorem Arm.interior (nf : NoFork X) (c : Continuous f)
    (p : InjOn f (Icc a b)) {x : ℝ} (j : x ∈ Ioo a b) (w : Arm (f x) g)
    (escape : ∀ t : ℝ, 0 < t → t ≤ 1 → g t ∉ f '' Icc a b) : False := by
  have hx := Ioo_subset_Icc_self j
  let l := f ∘ stretch x a
  let r := f ∘ stretch x b
  have left (s) (hs : s ∈ Icc (0:ℝ) 1) :
      stretch x a s ∈ Icc a b ∧ stretch x a s ≤ x := by
    have e := (stretch_between j.1.le hs).2
    exact ⟨⟨e.1,e.2.trans hx.2⟩,e.2⟩
  have right (s) (hs : s ∈ Icc (0:ℝ) 1) :
      stretch x b s ∈ Icc a b ∧ x ≤ stretch x b s := by
    have e := (stretch_between j.2.le hs).1
    exact ⟨⟨hx.1.trans e.1,e.2⟩,e.1⟩
  have other {k : ℝ → X} (m : k '' Icc 0 1 ⊆ f '' Icc a b) : Separate k g (f x) := by
    rintro _ e ⟨t,⟨u,v⟩,rfl⟩
    rcases u.eq_or_lt with z|z
    · rw [← z,w.start]
    exact (escape t z v (m e)).elim
  refine nf (f x) l r g ⟨c.comp (by unfold stretch; fun_prop),
    by simp [l,stretch],?_⟩ ⟨c.comp (by unfold stretch; fun_prop),
    by simp [r,stretch],?_⟩ w ?_ (other ?_) (other ?_)
  · intro t u v e
    have k := p (left t ⟨u.le,v⟩).1 hx e
    unfold stretch at k
    nlinarith [j.1]
  · intro t u v e
    have k := p (right t ⟨u.le,v⟩).1 hx e
    unfold stretch at k
    nlinarith [j.2]
  · rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,e⟩
    have v := p (right t ht).1 (left s hs).1 e
    exact congrArg f (le_antisymm (left s hs).2 (v ▸ (right t ht).2))
  · rintro _ ⟨s,hs,rfl⟩
    exact ⟨_,(left s hs).1,rfl⟩
  rintro _ ⟨s,hs,rfl⟩
  exact ⟨_,(right s hs).1,rfl⟩
end
end ModularTime.Epoch
