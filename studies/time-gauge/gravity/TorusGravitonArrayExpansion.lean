import TorusGravitonArrayBase

/-! # Ordered finite product expansion for all outcome assignments -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair.ArrayMeter
open AntiWick.Infinite (End)
open Sample (Hilbert ev ev_eq Positive raw)
open Finset
open scoped InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 950000
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {K : ι → End} {m : ℕ} {x : Hilbert} {η : ℝ}

variable {α : Type*} [Fintype α]

private theorem sum_update (i : ι) (g : (ι → α) → End) :
    Fintype.card α • ∑ p, g p = ∑ p, ∑ k, g (Function.update p i k) := by
  let f : (ι → α) × α → (ι → α) × α := fun a => (Function.update a.1 i a.2,a.1 i)
  have hf : Function.Involutive f := by
    rintro ⟨p,k⟩
    simp only [f,Function.update_idem,Function.update_self,Function.update_eq_self]
  have e := Equiv.sum_comp (Function.Involutive.toPerm f hf) (fun a => g a.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at e
  simpa only [Finset.sum_const,Finset.card_univ,← Finset.smul_sum] using e.symm

private theorem sum_cons (i : ι) (s : List ι) (hi : i ∉ s) (W : ι → α → End) :
    Fintype.card α • (∑ p : ι → α, word (i::s) (fun j => W j (p j))) =
      (∑ k : α, W i k) * ∑ p : ι → α, word s (fun j => W j (p j)) := by
  rw [sum_update i,Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [word_cons,Function.update_self]
  exact congrArg (W i k * ·) (word_congr fun j hj => by
    rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))])

private theorem scaled_sum (s : List ι) (hs : s.Nodup) (W : ι → α → End) :
    Fintype.card α ^ s.length • (∑ p : ι → α, word s (fun j => W j (p j))) =
      Fintype.card (ι → α) • word s (fun j => ∑ k, W j k) := by
  induction s with
  | nil => simp only [List.length_nil,pow_zero,one_smul,word_nil,sum_const,card_univ]
  | cons i s ih =>
    obtain ⟨hi,hs'⟩ := List.nodup_cons.mp hs
    rw [List.length_cons,pow_succ',mul_nsmul,sum_cons i s hi,word_cons,← mul_smul_comm,
      ih hs',mul_smul_comm]

/-- Finite distributivity in a specified order requires no commutativity of the operators. -/
theorem expand [Nonempty α] (W : ι → α → End) :
    (∑ p : ι → α, word univ.toList (fun j => W j (p j))) =
      word univ.toList (fun j => ∑ k, W j k) := by
  have h := scaled_sum univ.toList (Finset.nodup_toList _) W
  rw [Finset.length_toList,Finset.card_univ,← Fintype.card_fun] at h
  have hp : (Fintype.card (ι → α) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos (α:=ι → α)).ne'
  rw [← Nat.cast_smul_eq_nsmul ℂ,← Nat.cast_smul_eq_nsmul ℂ] at h
  have e := congrArg ((Fintype.card (ι → α) : ℂ)⁻¹ • ·) h
  simpa only [inv_smul_smul₀ hp] using e

theorem total (K : ι → End) (m : ℕ) :
    ∑ p : Outcome ι m, measurement K m p = 1 := by
  rw [show (∑ p : Outcome ι m, measurement K m p) = _ from
    expand (fun i => Sample.measurement (K i) m)]
  simp only [Sample.measurement,Sample.total,word_one]

#print axioms expand
#print axioms total

end ADM.Quantum.Osgood.Pair.ArrayMeter
