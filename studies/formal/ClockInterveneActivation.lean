import Formal.ClockInterveneCommon

/-! The precise criterion for any finite copy count and an arbitrary stationary rival at that total batch size. Conditioning on a chosen outcome is not used. -/
noncomputable section
namespace ClockNetwork.Intervene.Visibility
open Sector PairTest Carrier Complex Finset
open scoped ComplexConjugate

namespace Collective
open scoped Classical
variable {A B C D : Type}
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable {ρ : Table (A × B)} {τ : Table (C × D)}
variable (J : Laws A B C D)

omit [Fintype A] [Fintype B] in
theorem shared_of_active (u : State τ) (n : ℕ)
    (w : (repeatLaw J n).active (power n ρ) (power n τ)) :
    shared J ρ τ := by
  obtain ⟨d,h,k,a⟩ := (meet J ρ τ n).mp w
  have b := reverse u.gram k
  rw [neg_neg] at b
  exact ⟨d,subset h,subset b,a⟩

theorem activation (s : State ρ) (u : State τ) :
    shared J ρ τ ↔ ∃ n : ℕ, 0 < n ∧ (repeatLaw J n).active (power n ρ) (power n τ) := by
  constructor
  · rintro ⟨v,p,q,r⟩
    obtain ⟨k,a,h⟩ := realize s p
    obtain ⟨l,b,g⟩ := realize u q
    have x : (l*k) • v ∈ allSizes J.h J.k s := by rw [mul_smul]; exact nsmul_mem h _
    have y : (l*k) • v ∈ allSizes J.l J.m u := by
      rw [Nat.mul_comm,mul_smul]; exact nsmul_mem g _
    have e : ((l*k) • v).1 + ((l*k) • v).2 ≠ 0 := by
      rw [Prod.smul_fst,Prod.smul_snd,← smul_add,nsmul_eq_mul]
      exact mul_ne_zero (by positivity) r
    obtain ⟨i,wi⟩ := x
    obtain ⟨j,wj⟩ := y
    refine ⟨i+j+1,by omega,(meet _ _ _ _).mpr ⟨_,grow s wi (by omega),?_,e⟩⟩
    exact reverse u.gram (grow u wj (by omega))
  rintro ⟨n,_,h⟩
  exact shared_of_active _ u n h

theorem upward (s : State ρ) (u : State τ) {n m : ℕ} (k : n ≤ m)
    (h : (repeatLaw J n).active (power n ρ) (power n τ)) :
    (repeatLaw J m).active (power m ρ) (power m τ) := by
  obtain ⟨w,a,b,g⟩ := (meet J ρ τ n).mp h
  exact (meet _ _ _ _).mpr ⟨w,grow s a k,grow u b k,g⟩

/-- If a finite witness exists, one can state an exact threshold on
the number of identically prepared pairs, for every finite memory size. -/
theorem threshold (s : State ρ) (u : State τ) (h : shared J ρ τ) :
    ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, 0 < n →
      ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
        (E : X → ℝ) (G : Y → ℝ),
        (repeatLaw J n).Simulates E G (power n ρ) (power n τ) ↔ n < k := by
  have e := (activation J s u).mp h
  let k := Nat.find e
  have w := Nat.find_spec e
  refine ⟨k,w.1,?_⟩
  intro n hn X Y _ _ _ _ E G
  rw [Laws.classification _ _ _ (power_state s n) (power_state u n)]
  constructor
  · exact fun z => lt_of_not_ge fun g => z (upward J s u g w.2)
  exact fun g v => (not_le.mpr g) (Nat.find_min' e ⟨hn,v⟩)

/-- The iff is for the existence of some finite collective test.
The adversary may be correlated across the entire batch. -/
theorem finite_test (s : State ρ) (u : State τ) {X Y : Type}
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] (E : X → ℝ) (G : Y → ℝ) :
    (∃ n : ℕ, 0 < n ∧ ¬ (repeatLaw J n).Simulates E G (power n ρ) (power n τ)) ↔
    shared J ρ τ := by
  simp only [Laws.classification _ _ _ (power_state s _) (power_state u _),not_not]
  exact (activation J s u).symm
end Collective

end ClockNetwork.Intervene.Visibility
