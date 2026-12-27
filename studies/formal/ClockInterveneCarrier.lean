import Formal.ClockInterveneSupport

/-! A stationary source has to place every coherent alternative
inside a common energy sector *before* the second emission. Distinct
energy gaps from unrelated sectors cannot be combined to evade the test. -/
noncomputable section
namespace ClockNetwork.Intervene.Carrier
open Sector PairTest Complex Finset
open scoped ComplexConjugate

variable {A B I M D : Type}

def part (H : A → ℝ) (t : ℝ) (ρ : Table A) : Table A := fun i j =>
  if H i = t then if H j = t then ρ i j else 0 else 0

theorem part_positive (H : A → ℝ) (t : ℝ) {ρ : Table A} (h : Positive ρ) :
    Positive (part H t ρ) := by
  obtain ⟨C,inst,w,g⟩ := h
  refine ⟨C,inst,fun i k => if H i = t then w i k else 0,?_⟩
  intro i j
  by_cases e : H i = t <;> by_cases f : H j = t <;> simp [part,e,f,g]

theorem split_levels [Fintype A] (H : A → ℝ) (ρ : Table A) (i j : A) :
    cut H ρ i j = ∑ t : Set.range H, part H t ρ i j := by
  classical
  let t : Set.range H := ⟨H i,i,rfl⟩
  rw [sum_eq_single t]
  · simp [cut,part,t,eq_comm]
  · intro u _ hu
    exact if_neg (show H i ≠ u.val from fun g => hu (Subtype.ext g.symm))
  · simp

variable [Fintype M] [Fintype D]

theorem output_split [Fintype A] (H : A → ℝ) (E : M → ℝ) (ρ : Table (A × M))
    (V : Send M B D) (x y : A × B) :
    emit (cut (sumLaw H E) ρ) V x y =
      ∑ t : Set.range (sumLaw H E), emit (part (sumLaw H E) t ρ) V x y := by
  simp only [emit,split_levels,sum_mul]
  rw [sum_comm (s := (univ : Finset (Set.range (sumLaw H E))))]
  exact sum_congr rfl fun _ _ => sum_comm

def Present (a : ℝ) (E : M → ℝ) (t : ℝ) := ∃ m, a + E m = t

variable [Fintype I]

def covers (L : I → ℝ) (E : M → ℝ) (t : ℝ) : Finset I := by
  classical
  exact univ.filter fun i => Present (L i) E t

omit [Fintype M] in
theorem cover_iff (L : I → ℝ) (E : M → ℝ) (t : ℝ) (i : I) :
    i ∈ covers L E t ↔ ∃ m, L i + E m = t := by
  classical
  simp [covers,Present]

/-- k can be the largest number of first emissions compatible
with a *single* total energy at the handoff. -/
theorem carrier_bound [Fintype A] {H : A → ℝ} {E : M → ℝ}
    (x : I → A × B) {ρ : Table (A × M)} (s : State ρ)
    (p : Invariant (sumLaw H E) ρ) (V : Send M B D) {k : ℕ}
    (w : ∀ t, (covers (fun i => H (x i).1) E t).card ≤ k) :
    bright x (emit ρ V) ≤ (k:ℝ) * mass x (emit ρ V) := by
  rw [← cut_eq p]
  refine add_bound x _ (output_split H E ρ V) fun t =>
    part_bound (preserves_positive (part_positive _ _ s.gram) V) x _ ?_ (w t)
  intro i hi j
  rw [cover_iff] at hi
  unfold emit
  refine sum_eq_zero fun m _ => sum_eq_zero fun n _ => ?_
  have a : sumLaw H E ((x i).1,m) ≠ t.val := fun u => hi ⟨m,u⟩
  simp [part,a]

def Fits (L : I → ℝ) (E : M → ℝ) := ∃ t, ∀ i, ∃ m, L i + E m = t

omit [Fintype M] in
theorem missing {L : I → ℝ} {E : M → ℝ} (h : ¬ Fits L E) (t : ℝ) :
    (covers L E t).card < Fintype.card I := by
  classical
  rw [← card_univ]
  apply card_lt_card
  refine ⟨subset_univ _,fun e => h ⟨t,fun i => ?_⟩⟩
  exact (cover_iff _ _ _ _).mp (e (mem_univ i))

theorem detection [Fintype A] {H : A → ℝ} {E : M → ℝ}
    (x : I → A × B) {ρ : Table (A × M)} (s : State ρ)
    (p : Invariant (sumLaw H E) ρ) (V : Send M B D)
    (h : ((Fintype.card I - 1 : ℕ):ℝ) * mass x (emit ρ V) < bright x (emit ρ V)) :
    Fits (fun i => H (x i).1) E := by
  by_contra g
  exact h.not_ge (carrier_bound x s p V fun t => Nat.le_sub_one_of_lt (missing g t))

theorem size_needed {L : I → ℝ} {E : M → ℝ} (g : Function.Injective L)
    (h : Fits L E) : Fintype.card I ≤ Fintype.card M := by
  obtain ⟨t,u⟩ := h
  choose f v using u
  apply Fintype.card_le_of_injective f
  intro i j e
  apply g
  have a := v i
  rw [e] at a
  exact add_right_cancel (a.trans (v j).symm)

theorem count_cover {L : I → ℝ} (g : Function.Injective L) (E : M → ℝ) (t : ℝ) :
    (covers L E t).card ≤ Fintype.card M := by
  have h : Fits (fun i : ↥(covers L E t) => L i) E :=
    ⟨t,fun i => (cover_iff L E t i).mp i.property⟩
  have z := size_needed (fun _ _ e => Subtype.ext (g e)) h
  simpa using z

end ClockNetwork.Intervene.Carrier
