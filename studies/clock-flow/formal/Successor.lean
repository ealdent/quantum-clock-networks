import ClockFlow.Wiring
import ClockFlow.Cuts

/-! Construct the successor used by the cut test from the inferred list. -/
noncomputable section
namespace ClockFlow.Cut
variable {P : Type*} {f g : P → P} {l : List P} {i j : P}

def Follows (f : P → P) : P → List P → P → Prop
  | a, [], b => f a = b
  | a, k :: t, b => f a = k ∧ Follows f k t b

theorem Follows.congr (h : Follows f i l j)
    (e : ∀ x ∈ i :: l, f x = g x) : Follows g i l j := by
  induction l generalizing i with
  | nil => exact (e i (by simp)).symm.trans h
  | cons k t ih =>
    exact ⟨(e i (by simp)).symm.trans h.1, ih h.2 (fun x hx => e x (List.mem_cons_of_mem _ hx))⟩

theorem successor_exists (nd : (i :: l).Nodup) (j : P) : ∃ f, Follows f i l j := by
  classical
  induction l generalizing i with
  | nil => exact ⟨fun _ => j,rfl⟩
  | cons k t ih =>
    obtain ⟨no,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨g,hg⟩ := ih tail
    refine ⟨Function.update g i k,Function.update_self _ _ _,hg.congr ?_⟩
    intro x hx
    have ne : x ≠ i := by rintro rfl; exact no hx
    rw [Function.update_of_ne ne]

theorem Follows.walk (h : Follows f i l j)
    {p : P → Prop} (step : ∀ a, p a → p (f a)) :
    ∀ k ∈ i :: l, (p i → p k) ∧ (p k → p j) := by
  induction l generalizing i with
  | nil =>
    intro k hk
    have e : k = i := by simpa using hk
    subst k
    exact ⟨id,fun hi => (show f i = j from h) ▸ step i hi⟩
  | cons a t ih =>
    have to_a : p i → p a := fun hi => h.1 ▸ step i hi
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hm
    · exact ⟨id,(ih h.2 a (by simp)).2.comp to_a⟩
    · exact ⟨(ih h.2 k hm).1.comp to_a, (ih h.2 k hm).2⟩

theorem Follows.tour (h : Follows f i l i) (all : ∀ a, a ∈ i :: l) : Tour f := by
  rintro p ⟨a,ha⟩ step b
  exact (h.walk step b (all b)).1 ((h.walk step a (all a)).2 ha)

theorem Follows.edges (h : Follows f i l j) {x w : P → ℂ} {u c : ℂ}
    (a : Links c x w (i :: l) u (x j - c • w j)) :
    ∀ k ∈ i :: l, x k + c • w k = x (f k) - c • w (f k) := by
  induction l generalizing u i with
  | nil =>
    intro k hk
    obtain rfl : k = i := by simpa using hk
    rw [show f k = j from h]
    exact a.2.symm
  | cons m t ih =>
    intro k hk
    rcases List.mem_cons.mp hk with rfl | hm
    · rw [h.1]
      exact a.2.1.symm
    · exact ih h.2 a.2 k hm

theorem law_of_circle {W : (P → ℂ) →ₗ[ℂ] (P → ℂ)} {c : ℂ} {d : P → ℂ}
    (all : ∀ a, a ∈ i :: l) (nd : (i :: l).Nodup)
    (hd : ∀ k, star (d k) = d k) (hc : star c = -c) (hn : c ≠ 0)
    (route : ∀ X, Around c d X (W X) (i :: l)) :
    ∃ f, Follows f i l i ∧ Law f c d W := by
  obtain ⟨f,h⟩ := successor_exists nd i
  refine ⟨f,h,h.tour all,hd,hc,hn,?_⟩
  intro X k
  obtain ⟨u,e⟩ := route X
  have v := e.1
  rw [← v] at e
  exact h.edges e k (all k)

theorem law_of_line [Fintype P] [DecidableEq P] {A L : Matrix P P ℂ} {c h : ℂ}
    (line : Line (center (solo L) h) c l)
    (ha : A * L = 1) (hl : L * A = 1)
    (herm : L.IsHermitian) (hh : star h = h) (hc : star c = -c) (hn : c ≠ 0) :
    ∃ f, Follows f none (l.map some) none ∧ Law f c (calib L h) (loadMap A) := by
  refine law_of_circle line.covers_all ?_ (calib_real herm hh) hc hn
    (line.all_loads ha hl hn)
  exact List.nodup_cons.mpr ⟨by simp, line.nodup.map (by intro i j e; simpa using e)⟩

end ClockFlow.Cut
