import ClockFlow.Swept
import ClockFlow.Cells

/-! Move the timelike tube theorem from scalar boundary values to
operator algebras. Future coordinates here are x=u and y=-v. -/
noncomputable section
namespace ClockFlow.Lab
open Set Wedge Rays Tube
variable {A : Type*} [Monoid A] {M : ℝ → ℝ → Set A}
  {S : Set A} {a b c d x y u v l : ℝ}


def room (M : ℝ → ℝ → Set A) (a b c d : ℝ) := cell M a (-d) c (-b)
def Edge (M : ℝ → ℝ → Set A) (u v x y : ℝ) := room M x y (x+u) (y+v)
def Sees (M : ℝ → ℝ → Set A) (S : Set A) (u v x y : ℝ) := Edge M u v x y ⊆ alg S

theorem fit (o : Order M) (p : x ∈ Icc a (c-u)) (q : y ∈ Icc b (d-v)) :
    Edge M u v x y ⊆ room M a b c d :=
  o.smaller p.1 (by linarith [q.2]) (by linarith [p.2]) (by linarith [q.1])

/-- For a particular failure of inclusion, take an operator in the
small cell and a commuting test of S which fails to commute with that
operator. Compact spectral supports on the two exterior test vectors
give the two tube boundary functions in the text. -/
def Detect (M : ℝ → ℝ → Set A) :=
  ∀ S u v x y, 0 ≤ u → 0 ≤ v → ¬ Sees M S u v x y →
    ∃ F G, Face 1 F ∧ Face (-1) G ∧ ¬ same F G x y ∧
      ∀ i j, Sees M S u v i j → same F G i j

theorem propagate (p : Detect M) (h : 0 ≤ u) (k : 0 ≤ v) :
    Span (Sees M S u v) := by
  intro a b c d e f z x i y j
  by_contra l
  obtain ⟨F,G,t,r,w,s⟩ := p S u v x y h k l
  apply w
  apply tiles t r a b c d e f _ x i y j
  obtain ⟨δ,g,q⟩ := z
  exact ⟨δ,g,fun i hi j hj k => s _ _ (q i hi j hj k)⟩

variable {T : Type*} [LinearOrder T] [TopologicalSpace T] [PreconnectedSpace T]
    {L B R H : T → ℝ}

theorem travel (p : Detect M) (o : Order M) (h : 0 ≤ u) (k : 0 ≤ v)
    (t : Sweep L B R H) (wide : ∀ i, L i+u < R i) (tall : ∀ i, B i+v < H i)
    (lab : ∀ i, room M (L i) (B i) (R i) (H i) ⊆ alg S)
    (i : T) (first : ∀ j, i ≤ j) (j : T) :
    Solid (Sees M S u v) (L i) (B i) (R j-u) (H j-v) := by
  have g : Sweep L B (fun t => R t-u) (fun t => H t-v) :=
    ⟨t.startX,t.startY,t.endX.sub continuous_const,t.endY.sub continuous_const,
      fun k => by linarith [wide k],fun k => by linarith [tall k],
      t.ma,t.mb,fun _ _ k => sub_le_sub (t.mx k) le_rfl,
      fun _ _ k => sub_le_sub (t.my k) le_rfl⟩
  apply sweep (propagate p h k) g _ i first j
  exact fun j _ a _ b => (fit o a b).trans (lab j)

end ClockFlow.Lab
