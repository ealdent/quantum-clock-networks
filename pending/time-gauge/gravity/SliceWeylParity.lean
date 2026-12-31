import SliceWeylParityBase

/-! # The rational energy gaps in any fixed charge sector are even integers -/
noncomputable section
namespace ADM.Slice.Tidal.Fock.Parity
open Filter WaveSharp
open Scalar (omega)
open scoped Real Topology
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 3000

variable {μ ν : Occ} {n : ℤ} {r : ℚ}

/-- Even when charge changes, integer energy and the sum of charge components
have the same parity change. -/
theorem gap_parity (h : total μ - total ν = (n:ℝ)) :
    Even (n - (flux (charge μ) - flux (charge ν))) := by
  have hi := (difference μ ν).2
  rw [h] at hi
  have he : Even (n^2 - (flux (charge μ) - flux (charge ν))) := by
    apply half_even
    rw [Int.cast_sub,Int.cast_pow]
    exact hi
  rw [show n - (flux (charge μ) - flux (charge ν)) =
      (n^2 - (flux (charge μ) - flux (charge ν))) - n*(n-1) by ring]
  exact he.sub (Int.even_mul_pred_self n)

theorem gap_even_of_eq (hq : charge μ = charge ν) (h : total μ - total ν = (n:ℝ)) :
    Even n := by simpa only [hq,sub_self,sub_zero] using gap_parity h

theorem gap_even (hμ : charge μ = 0) (hν : charge ν = 0)
    (hn : total μ - total ν = (n:ℝ)) : Even n :=
  gap_even_of_eq (hμ.trans hν.symm) hn

theorem gap_ne_one (hμ : charge μ = 0) (hν : charge ν = 0) :
    total μ - total ν ≠ 1 := by
  intro he
  exact Int.not_even_one (gap_even hμ hν (n := 1) (by simpa using he))

theorem rational_gap_of_eq (hq : charge μ = charge ν) (h : total μ - total ν = (r:ℝ)) :
    ∃ m : ℤ, r = 2 * (m:ℚ) := by
  have hi := (difference μ ν).1
  rw [h] at hi
  obtain ⟨n,rfl⟩ := rat_integer hi
  have hn : total μ - total ν = (n:ℝ) := by simpa using h
  obtain ⟨m,hm⟩ := gap_even_of_eq hq hn
  exact ⟨m,by rw [hm,Int.cast_add,two_mul]⟩

theorem rational_gap (hμ : charge μ = 0) (hν : charge ν = 0)
    (h : total μ - total ν = (r:ℝ)) : ∃ m : ℤ, r = 2 * (m:ℚ) :=
  rational_gap_of_eq (hμ.trans hν.symm) h

/-- Realize every nonnegative even energy by equal populations at ±e₀. -/
private theorem pairs (N : ℕ) :
    ∃ μ : Occ, ¬HasZero μ ∧ charge μ = 0 ∧ total μ = 2 * (N:ℝ) := by
  let k : Momentum := Pi.single 0 1
  have hk : k ≠ 0 := by
    intro he
    have h := congrFun he 0
    simp [k] at h
  have he : omega k = 1 := by simp [omega,k,Pi.single_apply]
  have hn : omega (-k) = 1 := by simpa [omega] using he
  refine ⟨Multiset.replicate N (code (k,0)) + Multiset.replicate N (code (-k,0)),?_,?_,?_⟩
  · rintro ⟨j,hj,hz⟩
    rcases Multiset.mem_add.mp hj with hm|hm
    · rw [(Multiset.mem_replicate.mp hm).2,code.symm_apply_apply] at hz
      exact hk hz
    · rw [(Multiset.mem_replicate.mp hm).2,code.symm_apply_apply] at hz
      exact (neg_ne_zero.mpr hk) hz
  · simp [charge,Multiset.map_add,Multiset.sum_replicate]
  · simp [total,Multiset.map_add,Multiset.sum_replicate,he,hn,two_mul]

theorem rational_gap_iff (r : ℚ) :
    (∃ μ ν : Occ, ¬HasZero μ ∧ ¬HasZero ν ∧ charge μ = 0 ∧ charge ν = 0 ∧
      total μ - total ν = (r:ℝ)) ↔ ∃ m : ℤ, r = 2 * (m:ℚ) := by
  constructor
  · rintro ⟨μ,ν,_,_,hm,hn,h⟩
    exact rational_gap hm hn h
  · rintro ⟨m,rfl⟩
    obtain ⟨μ,hm,hq,he⟩ := pairs m.toNat
    obtain ⟨ν,hn,hq',he'⟩ := pairs (-m).toNat
    refine ⟨μ,ν,hm,hn,hq,hq',?_⟩
    have h : (m.toNat:ℤ) - ((-m).toNat:ℤ) = m := by omega
    have h' : (m.toNat:ℝ) - ((-m).toNat:ℝ) = m := by exact_mod_cast h
    rw [he,he',← mul_sub,h']
    push_cast
    rfl

#print axioms gap_parity
#print axioms gap_even
#print axioms gap_ne_one
#print axioms rational_gap_of_eq
#print axioms rational_gap_iff
end ADM.Slice.Tidal.Fock.Parity
