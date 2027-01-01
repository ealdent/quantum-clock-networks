import ClockFlow.MixPeriod

/-! The period is exactly the number of recovered readings.
Every reading has the same multiplicity. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {U V : Local I} {i j k : I} {n m : ℤ}

def period (r : Reversible U) := Nat.card (Reading (single r))

theorem period_positive (r : Reversible U) [Nonempty I] : 0 < period r := by
  letI : Finite (Reading (single r)) := Finite.of_surjective _ (every (single r))
  letI : Nonempty (Reading (single r)) := Nonempty.map (read r) inferInstance
  exact Nat.card_pos

theorem loops (r : Reversible U) (c : connected U) (i : I) (n : ℤ) :
    Walk U i i n ↔ (period r : ℤ) ∣ n := by
  letI : Finite (Reading (single r)) := Finite.of_surjective _ (every (single r))
  letI := Fintype.ofFinite (Reading (single r))
  have h : (tick r).IsCycleOn (↑(univ : Finset (Reading (single r)))) := by
    rw [coe_univ]
    exact ⟨(tick r).bijective.bijOn_univ,fun x _ y _ => (one_orbit r).mp c x y⟩
  rw [walk_iff r,h.zpow_apply_eq (mem_univ _),card_univ,period,Nat.card_eq_fintype_card]

open scoped Classical in
def size (C : Kit I) (x : Reading C) :=
  (univ.filter (fun i => label C i=x)).card

theorem size_eq (C : Kit I) (x : Reading C) :
    (size C x:ℂ) = trace (event C x) := by
  classical
  simp [size,event,trace]

theorem size_step {C : Kit I} (u : Made C U) (x : Reading C) :
    size C (permute u x) = size C x := by
  have a := probability u x 1
  rw [Matrix.mul_one,Matrix.mul_one,u.unit.2,Matrix.mul_one,← size_eq,← size_eq] at a
  exact_mod_cast a

theorem equal_sizes (r : Reversible U) (c : connected U) (x y : Reading (single r)) :
    size (single r) x = size (single r) y := by
  letI : Finite (Reading (single r)) := Finite.of_surjective _ (every (single r))
  obtain ⟨n,rfl⟩ := ((one_orbit r).mp c x y).exists_nat_pow_eq
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ',Equiv.Perm.mul_apply]
    exact ih.trans (size_step (step r) _).symm

theorem dimensions (r : Reversible U) (c : connected U) (x : Reading (single r)) :
    Fintype.card I = period r * size (single r) x := by
  classical
  letI : Finite (Reading (single r)) := Finite.of_surjective _ (every (single r))
  letI := Fintype.ofFinite (Reading (single r))
  calc
    Fintype.card I = ∑ y, size (single r) y :=
      card_eq_sum_card_fiberwise (f := label (single r)) (fun _ _ => mem_univ _)
    _ = ∑ _y : Reading (single r), size (single r) x :=
      sum_congr rfl (fun y _ => equal_sizes r c y x)
    _ = _ := by simp [period,Nat.card_eq_fintype_card]

end ClockFlow.Mixing
