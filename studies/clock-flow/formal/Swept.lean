import ClockFlow.CornerFill

/-! The entire chronological rectangle swept by a continuous
chain of open observation windows. Compact time intervals suffice. -/
noncomputable section
namespace ClockFlow.Tube
open Complex Filter Topology Set MeasureTheory Metric
variable {s : Set ℂ} {z w d : ℂ} {a b h x y : ℝ}
variable {F G : ℂ × ℂ → ℂ} {n : ℕ}
variable {u v r i j : ℝ} {P : ℝ → ℝ → Prop}


theorem sew (m : Span P)
    (k : Solid P a b i j) (l : Solid P u v x y)
    (p : a ≤ u) (q : b ≤ v) (g : u < i) (h : v < j)
    (e : i ≤ x) (f : j ≤ y) : Solid P a b x y := by
  have t : Solid P a v x y :=
    fill m p (g.trans_le e) h (fun s l t r =>
      k s ⟨l.1,l.2.trans g.le⟩ t ⟨q.trans r.1,r.2⟩) l
  have z := fill m.swap q (h.trans_le f) (p.trans_lt g)
    (fun s l t r => k t r s ⟨l.1,l.2.trans h.le⟩)
    (fun s l w r => t w r s l)
  exact fun i hi j hj => z j hj i hi

variable {T : Type*} [LinearOrder T] [TopologicalSpace T] [PreconnectedSpace T]
    {A B X Y : T → ℝ}

structure Sweep (A B X Y : T → ℝ) : Prop where
  startX : Continuous A
  startY : Continuous B
  endX : Continuous X
  endY : Continuous Y
  ax : ∀ t, A t < X t
  by' : ∀ t, B t < Y t
  ma : Monotone A
  mb : Monotone B
  mx : Monotone X
  my : Monotone Y

theorem sweep (m : Span P) (t : Sweep A B X Y)
    (whole : ∀ i, Solid P (A i) (B i) (X i) (Y i))
    (i : T) (first : ∀ j, i ≤ j) (j : T) :
    Solid P (A i) (B i) (X j) (Y j) := by
  let Q := fun j => Solid P (A i) (B i) (X j) (Y j)
  have bump (s r : T) (a : A r < X s) (b : B r < Y s) (h : Q s) : Q r := by
    rcases le_total r s with u | u
    · exact fun v k w l => h v ⟨k.1,k.2.trans (t.mx u)⟩ w ⟨l.1,l.2.trans (t.my u)⟩
    exact sew m h (whole r) (t.ma (first r)) (t.mb (first r)) a b (t.mx u) (t.my u)
  have c : IsLocallyConstant Q := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro s
    filter_upwards [t.startX.continuousAt.eventually (gt_mem_nhds (t.ax s)),
      t.startY.continuousAt.eventually (gt_mem_nhds (t.by' s)),
      t.endX.continuousAt.eventually (lt_mem_nhds (t.ax s)),
      t.endY.continuousAt.eventually (lt_mem_nhds (t.by' s))] with r a b u v
    exact propext ⟨bump r s u v,bump s r a b⟩
  exact (c.apply_eq_of_preconnectedSpace i j).mp (show Q i from whole i)

theorem tube (p : Face 1 F) (q : Face (-1) G) (t : Sweep A B X Y)
    (whole : ∀ i, Solid (same F G) (A i) (B i) (X i) (Y i))
    (i : T) (first : ∀ j, i ≤ j) (j : T) :
    Solid (same F G) (A i) (B i) (X j) (Y j) :=
  sweep (tiles p q) t whole i first j

end ClockFlow.Tube
