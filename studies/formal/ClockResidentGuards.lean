import Formal.ClockResidentNotebook

/-! Two guarded tests on the *visible* registers only. Their sum
is positive, and zero has a local operational meaning. -/
noncomputable section
namespace ClockNetwork.Resident.Ring.Label
open Finset
variable {n : ℕ} (h : 2 ≤ n)

def toggle (a : Legal n) (i : Fin n) : Legal n :=
  ⟨link i a.val,(preserves h i a.val).trans a.property⟩

def compare : Fin n × Bool → Word n → Word n
  | (i,false),(a,t) => (a, if a.val i then t else StillGround.flip i t)
  | (i,true),(a,t) => (if t i then a else toggle h a i, t)

theorem undo (p : Fin n × Bool) : Function.Involutive (compare h p) := by
  rintro ⟨a,t⟩
  have inv (i : Fin n) : toggle h (toggle h a i) i = a :=
    Subtype.ext (Ring.reverse h i _)
  rcases p with ⟨i,_|_⟩
  · cases k : a.val i <;> simp [compare,k]
  · cases k : t i <;> simp [compare,k,inv]

def device : Law (Word n) (Fin n × Bool) := ⟨fun _ => 0,compare h,undo h⟩

variable [NeZero n] {R : Type} [Fintype R] (F : State n R)

def penalty := ∑ p, ∑ r, Law.mass ((device h).P p (fun w => F w r))

theorem silence : penalty h F = 0 ↔ ∀ p w, F (compare h p w) = F w := by
  have e : penalty h F = ∑ r, (device h).energy (fun w => F w r) := by
    rw [penalty,sum_comm]
    simp only [Law.energy_eq,show ∀ w, (device h).cost w = 0 from fun _ => rfl,
      Nat.cast_zero,zero_mul,sum_const_zero,zero_add]
  rw [e,sum_eq_zero_iff_of_nonneg (fun r _ => (device h).positive _)]
  simp only [mem_univ,forall_true_left,Law.energy_zero,Law.Fit,device,ne_eq,
    not_true_eq_false,false_implies,implies_true,true_and,funext_iff]
  exact ⟨fun k p w r => k r p w,fun k r p w => k p w r⟩

theorem local_tests :
    Checks F ↔ (∀ w, Law.mass (F w) = 1) ∧ penalty h F = 0 := by
  rw [silence]
  constructor
  · intro c
    refine ⟨c.uniform,?_⟩
    rintro ⟨i,_|_⟩ ⟨a,t⟩
    · cases k : a.val i
      · simpa [compare,k] using ((zero_gap _ _ _).mp (c.dark a t i k)).symm
      · simp [compare,k]
    · cases k : t i
      · by_cases d : gate a.val i = true
        · have e : (toggle h a i).val = StillGround.flip i a.val := if_pos d
          simpa [compare,k] using ((zero_gap _ _ _).mp (c.enabled a (toggle h a i) t i e k)).symm
        · have e : toggle h a i = a := Subtype.ext (if_neg d)
          simp [compare,k,e]
      · simp [compare,k]
  · rintro ⟨u,v⟩
    refine ⟨u,?_,?_⟩
    · intro a t i d
      apply (zero_gap _ _ _).mpr
      simpa [compare,d] using (v (i,false) (a,t)).symm
    · intro a b t i e d
      have on := (Parity.active h i a).mp (e ▸ b.property)
      have q : toggle h a i = b := Subtype.ext ((if_pos on).trans e.symm)
      apply (zero_gap _ _ _).mpr
      simpa [compare,d,q] using (v (i,true) (a,t)).symm

end ClockNetwork.Resident.Ring.Label
