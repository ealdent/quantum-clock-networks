import Formal.RingObservation

/-!
Combine finitely many already-normalized experiments below a new root.
Each branch may have its own vertex space and depth. The local matrix
average at the new root suffices for every affine test downstream.
-/
noncomputable section
namespace RingJoin
open RingObservation RingAffine RingGap RingGram

variable {I E K : Type} [Fintype I] [Fintype K]

abbrev World (V : I → Type) := Option (Σ i, V i)

variable {V : I → Type} (T : ∀ i, History (V i)) (o : ∀ i, V i)
    {p : I → ℝ} (pos : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1)

def inside (i : I) (v : V i) : World V := some ⟨i,v⟩

def attach {A : Type} (a : A) (f : ∀ i, V i → A) : World V → A
  | none => a
  | some ⟨i,v⟩ => f i v

def next : World V → World V → Prop
  | none,w => ∃ i, w = inside i (o i)
  | some ⟨i,v⟩,w => ∃ u, (T i).next v u ∧ w = inside i u

include pos mass in
theorem above (f : I → ℝ) {a : ℝ} (h : a < ∑ i, p i * f i) : ∃ i, a < f i := by
  by_contra! low
  have le := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (low i) (pos i))
  rw [← Finset.sum_mul,mass,one_mul] at le
  exact h.not_ge le

def join (pos : ∀ i, 0 ≤ p i) (mass : ∑ i, p i = 1) : History (World V) where
  next := next T o
  height := attach (Finset.univ.sup (fun i => (T i).height (o i)) + 1) (fun i => (T i).height)
  shorter v w h := by
    rcases v with _|⟨i,v⟩
    · obtain ⟨i,rfl⟩ := h
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i => (T i).height (o i)) (Finset.mem_univ i))
    · obtain ⟨u,e,rfl⟩ := h
      exact (T i).shorter v u e
  Fair f := (∑ i, p i * f (inside i (o i))) = f none ∧ ∀ i, (T i).Fair (fun v => f (inside i v))
  constant c := ⟨by rw [← Finset.sum_mul,mass,one_mul],fun i => (T i).constant c⟩
  sub hf hg := ⟨by simp only [mul_sub,Finset.sum_sub_distrib,hf.1,hg.1],
    fun i => (T i).sub (hf.2 i) (hg.2 i)⟩
  mul c _ hf := ⟨by
      dsimp only
      conv_rhs => rw [← hf.1,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _,
    fun i => (T i).mul c (hf.2 i)⟩
  select hf v step a high := by
    rcases v with _|⟨i,v⟩
    · rw [← hf.1] at high
      obtain ⟨i,d⟩ := above pos mass _ high
      exact ⟨_,⟨i,rfl⟩,d⟩
    · obtain ⟨_,u,e,rfl⟩ := step
      obtain ⟨w,hw,h⟩ := (T i).select (hf.2 i) ⟨u,e⟩ high
      exact ⟨_,⟨w,hw,rfl⟩,h⟩

include pos mass
theorem root_live : ¬ (join T o pos mass).terminal none := by
  obtain ⟨i,_⟩ := above pos mass (fun _ => 1) (a := 0) (by simp [mass])
  exact fun h => h ⟨_,i,rfl⟩

theorem process (M : States E K) (H : ∀ i, V i → States E K)
    (each : ∀ i, Process (T i) (H i)) (ok : ∀ j, BlockOK (M j))
    (locality : ∃ a, ∀ i, Change a M (H i (o i)))
    (avg : ∀ j, (∑ i, p i • H i (o i) j) = M j) :
    Process (join T o pos mass) (attach M H) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro (_|⟨i,v⟩)
    · exact ok
    · exact (each i).ok v
  · rintro (_|⟨i,v⟩)
    · obtain ⟨a,d⟩ := locality
      exact ⟨a,by rintro _ ⟨k,rfl⟩; exact d k⟩
    · obtain ⟨a,d⟩ := (each i).step v
      exact ⟨a,by rintro _ ⟨w,e,rfl⟩; exact d w e⟩
  · intro j L
    refine ⟨?_,fun i => (each i).weak j L⟩
    change (∑ i, p i * L (H i (o i) j)) = L (M j)
    rw [← avg j,map_sum]
    simp only [map_smul,smul_eq_mul]
  · intro f localEq
    constructor
    · obtain ⟨g,fair,here,there⟩ := localEq none (root_live T o pos mass)
      refine (Finset.sum_congr rfl ?_).trans (fair.1.trans here.symm)
      intro i _
      exact congrArg (p i * ·) (there _ ⟨i,rfl⟩)
    · intro i
      apply (each i).localMean
      intro v hv
      have active : ¬(join T o pos mass).terminal (inside i v) := by
        obtain ⟨w,e⟩ := not_not.mp hv
        exact fun h => h ⟨_,w,e,rfl⟩
      obtain ⟨g,fair,here,there⟩ := localEq _ active
      exact ⟨_,fair.2 i,here,fun w e => there _ ⟨w,e,rfl⟩⟩

end RingJoin
