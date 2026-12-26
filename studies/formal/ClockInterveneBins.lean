import Formal.ClockInterveneOneDevice

/-! A retained label can be much coarser than an energy. For
each total energy intersect the allowed memory spectrum with a single
record value. These intersections govern what can still interfere. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

open scoped Classical
variable {A M B D K I : Type}

def blockOf (H : A → ℝ) (E : M → ℝ) (f : M → K) (x : A × M) :=
  (sumLaw H E x,f x.2)

def tray (g : A → K) (r : K) (ρ : Table A) : Table A := fun i j =>
  if g i = r then if g j = r then ρ i j else 0 else 0

theorem tray_pos (g : A → K) (r : K) {ρ : Table A} (p : Positive ρ) :
    Positive (tray g r ρ) := by
  obtain ⟨C,u,w,k⟩ := p
  refine ⟨C,u,fun i c => if g i = r then w i c else 0,?_⟩
  intro i j
  by_cases a : g i = r <;> by_cases b : g j = r <;> simp [tray,a,b,k]

variable [Fintype A] [Fintype M] [Fintype D]
theorem trays {H : A → ℝ} {E : M → ℝ} (f : M → K) {ρ : Table (A × M)}
    (p : Invariant (sumLaw H E) ρ) (x y : A × M) :
    sealed f ρ x y =
      ∑ t : Set.range (blockOf H E f), tray (blockOf H E f) t ρ x y := by
  let t : Set.range (blockOf H E f) := ⟨_,x,rfl⟩
  rw [sum_eq_single t]
  · by_cases e : sumLaw H E x = sumLaw H E y
    · simp [sealed,tray,t,blockOf,e,eq_comm]
    simp [sealed,tray,t,blockOf,p x y e]
  · intro r _ u
    exact if_neg (show blockOf H E f x ≠ r.val from fun a => u (Subtype.ext a.symm))
  · simp

theorem after_trays {H : A → ℝ} {E : M → ℝ} (f : M → K) {ρ : Table (A × M)}
    (p : Invariant (sumLaw H E) ρ) (V : Send M B D) (x y : A × B) :
    emit (sealed f ρ) V x y = ∑ t : Set.range (blockOf H E f),
      emit (tray (blockOf H E f) t ρ) V x y := by
  simp only [emit,trays f p,sum_mul]
  rw [sum_comm (s := (univ : Finset (Set.range (blockOf H E f))))]
  exact sum_congr rfl fun _ _ => sum_comm

variable [Fintype I]
def labels (L : I → ℝ) (E : M → ℝ) (f : M → K) (t : ℝ × K) :=
  univ.filter fun i => ∃ m, (L i + E m,f m) = t

def RoomFor (L : I → ℝ) (E : M → ℝ) (f : M → K) :=
  ∃ t r, ∀ i, ∃ m, L i + E m = t ∧ f m = r

theorem bin_bound {H : A → ℝ} {E : M → ℝ} (f : M → K) (x : I → A × B)
    {ρ : Table (A × M)} (s : State ρ) (p : Invariant (sumLaw H E) ρ) (V : Send M B D)
    {k : ℕ} (w : ∀ t, (labels (fun i => H (x i).1) E f t).card ≤ k) :
    bright x (emit (sealed f ρ) V) ≤ (k:ℝ) * mass x (emit (sealed f ρ) V) := by
  refine add_bound x _ (after_trays f p V) fun t =>
    part_bound (preserves_positive (tray_pos _ _ s.gram) V) x _ ?_ (w t)
  intro i hi j
  rw [labels,mem_filter] at hi
  unfold emit
  refine sum_eq_zero fun m _ => sum_eq_zero fun n _ => ?_
  have a : blockOf H E f ((x i).1,m) ≠ t.val := fun u => hi ⟨mem_univ _,m,u⟩
  simp [tray,a]

theorem incomplete {L : I → ℝ} {E : M → ℝ} {f : M → K}
    (u : ¬ RoomFor L E f) (t : ℝ × K) :
    (labels L E f t).card ≤ Fintype.card I - 1 := by
  apply Nat.le_sub_one_of_lt
  rw [← card_univ]
  apply card_lt_card
  refine ⟨subset_univ _,fun e => u ⟨t.1,t.2,fun i => ?_⟩⟩
  obtain ⟨m,a⟩ := (mem_filter.mp (e (mem_univ i))).2
  exact ⟨m,congrArg Prod.fst a,congrArg Prod.snd a⟩

end ClockNetwork.Intervene.Carrier
