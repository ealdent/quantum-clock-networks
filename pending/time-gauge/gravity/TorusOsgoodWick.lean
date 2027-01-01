import TorusOsgoodCCR

/-! # Explicit complex Hermite polynomials and both lowering laws -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick (Fock basis)
open AntiWick.Infinite (analyze law plane density coeff mode)
open Bargmann (mono)
set_option synthInstance.maxHeartbeats 230000
set_option synthInstance.maxSize 2500
set_option maxHeartbeats 650000
variable {κ : Type}

variable [DecidableEq κ]

private def raiseOn (i : κ) (f : {f : CF κ // WPoly f}) : {f : CF κ // WPoly f} :=
  ⟨create i f,f.property.create i⟩

private instance : LeftCommutative (raiseOn (κ:=κ)) :=
  ⟨fun i j f => Subtype.ext (create_comm f.property i j)⟩

def wick (μ ν : Multiset κ) : CF κ :=
  (μ.foldr raiseOn ⟨_,(WPoly.mono ν).star⟩).val

theorem wick_pol (μ ν : Multiset κ) : WPoly (wick μ ν) :=
  (μ.foldr raiseOn ⟨_,(WPoly.mono ν).star⟩).property

theorem wick_zero (ν : Multiset κ) : wick 0 ν = fun z => conj (mono ν z) := by
  rw [wick,Multiset.foldr_zero]

theorem wick_cons (i : κ) (μ ν : Multiset κ) : wick (i ::ₘ μ) ν = create i (wick μ ν) := by
  rw [wick,Multiset.foldr_cons]
  rfl

theorem ann_base (i : κ) (ν : Multiset κ) : annihilate i (wick 0 ν) = (fun _ => 0) := by
  induction ν using Multiset.induction_on with
  | empty =>
    rw [wick_zero]
    simp only [Bargmann.mono_zero,map_one]
    exact ann_const _ _
  | cons j ν ih =>
    have h : wick 0 (j ::ₘ ν) = fun z => conj (z j) * wick 0 ν z := by
      simp only [wick_zero,Bargmann.mono_cons,map_mul]
    rw [h]
    have e := partialZ_mul (WPoly.inverse j).lines (wick_pol 0 ν).lines (-Complex.I) i
    have a := ann_inverse i j
    unfold annihilate at *
    rw [e,a,ih]
    simp

theorem ann_wick (i : κ) (μ ν : Multiset κ) :
    annihilate i (wick μ ν) = fun z => (μ.count i:ℂ) * wick (μ.erase i) ν z := by
  induction μ using Multiset.induction_on with
  | empty => simp [ann_base]
  | cons j μ ih =>
    rw [wick_cons,ann_create (wick_pol _ _),ih,create_times (wick_pol _ _)]
    by_cases h : i = j
    · subst j
      rw [Multiset.count_cons_self,Multiset.erase_cons_head,← wick_cons]
      by_cases hm : i ∈ μ
      · rw [Multiset.cons_erase hm]
        simp [add_mul,add_comm]
      · simp [Multiset.count_eq_zero_of_notMem hm]
    · rw [Multiset.count_cons_of_ne h,Multiset.erase_cons_tail _ (Ne.symm h),wick_cons]
      simp [h]

theorem bar_inverse (i j : κ) :
    barD i (fun z => conj (z j)) = (fun _ => if i=j then 1 else 0) := by
  unfold barD partialZ
  rw [(line_coord _ _).star.eq,(line_coord _ _).star.eq]
  by_cases h : j=i
  · subst j; simp [axis]
  · simp [axis,h,Ne.symm h]

theorem bar_base (i : κ) (ν : Multiset κ) :
    barD i (wick 0 ν) = fun z => (ν.count i:ℂ) * wick 0 (ν.erase i) z := by
  induction ν using Multiset.induction_on with
  | empty =>
    unfold barD partialZ
    simp only [wick_zero,Bargmann.mono_zero,map_one]
    rw [(line_const _ _).eq,(line_const _ _).eq]
    simp
  | cons j ν ih =>
    have h : wick 0 (j ::ₘ ν) = fun z => conj (z j) * wick 0 ν z := by
      simp only [wick_zero,Bargmann.mono_cons,map_mul]
    have e := partialZ_mul (WPoly.inverse j).lines (wick_pol 0 ν).lines Complex.I i
    have a := bar_inverse i j
    unfold barD at *
    rw [h,e,a,ih]
    by_cases he : i = j
    · subst j
      rw [Multiset.count_cons_self,Multiset.erase_cons_head]
      by_cases hm : i ∈ ν
      · have eq (z : κ → ℂ) : conj (z i) * wick 0 (ν.erase i) z = wick 0 ν z := by
          conv_rhs => rw [← Multiset.cons_erase hm]
          simp only [wick_zero,Bargmann.mono_cons,map_mul]
        funext z
        rw [if_pos rfl,mul_left_comm,eq]
        push_cast
        ring
      · simp [Multiset.count_eq_zero_of_notMem hm]
    · rw [Multiset.count_cons_of_ne he,Multiset.erase_cons_tail _ (Ne.symm he)]
      simp [wick_zero,Bargmann.mono_cons,he,mul_left_comm]

theorem bar_wick (i : κ) (μ ν : Multiset κ) :
    barD i (wick μ ν) = fun z => (ν.count i:ℂ) * wick μ (ν.erase i) z := by
  induction μ using Multiset.induction_on with
  | empty => exact bar_base i ν
  | cons j μ ih =>
    rw [wick_cons,bar_create (wick_pol _ _),ih,create_times (wick_pol _ _),wick_cons]

#print axioms ann_wick
#print axioms bar_wick
end ADM.Quantum.Osgood
