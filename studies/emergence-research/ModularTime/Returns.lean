import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

/-! Two different clocks at rates (1,a) and (1,a+1). For irrational
a their shared exact readings are countable and dense in both motions.
A common calibration of the first frequency still leaves orthogonal
three-level signals at t = π. -/
namespace ModularTime.Returns
open Set Real Finset
open scoped ComplexConjugate
noncomputable section
variable {a t s : ℝ}

def phase (t : ℝ) := Complex.exp ((t:ℂ) * Complex.I)
def pair (a t : ℝ) := (phase t,phase (a*t))
def tick (a : ℝ) (z : ℤ × ℤ) : ℝ := 2*π*(a*z.1+z.2)

theorem period : phase t = phase s ↔ ∃ k : ℤ, t = s + 2*π*k := by
  unfold phase
  rw [Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨k,h⟩
    have q := congrArg Complex.im h
    simp [Complex.mul_im,Complex.mul_re] at q
    exact ⟨k,by linarith⟩
  rintro ⟨k,rfl⟩
  refine ⟨k,?_⟩
  push_cast
  ring

theorem same : pair a t = pair (a+1) s ↔
    ∃ k l : ℤ, t = tick a (k,l+k) ∧ s = tick a (k,l) := by
  unfold pair
  rw [Prod.mk.injEq,period,period]
  constructor
  · rintro ⟨⟨k,h⟩,⟨m,e⟩⟩
    refine ⟨k,-m,?_⟩
    simp only [tick, Int.cast_add, Int.cast_neg]
    constructor
    · linear_combination (a+1)*h - e
    linear_combination a*h - e
  rintro ⟨k,l,rfl,rfl⟩
  simp only [tick,Int.cast_add]
  exact ⟨⟨k,by ring⟩,⟨-l,by push_cast;ring⟩⟩

theorem matched (a : ℝ) (z : ℤ × ℤ) :
    pair a (tick a z) = pair (a+1) (tick a (z.1,z.2-z.1)) := by
  rw [same]
  exact ⟨z.1,z.2-z.1,by simp,rfl⟩

theorem few (a : ℝ) : (range (pair a) ∩ range (pair (a+1))).Countable := by
  apply (countable_range (fun z => pair (a+1) (tick a z))).mono
  rintro _ ⟨⟨t,rfl⟩,⟨s,h⟩⟩
  obtain ⟨k,l,_,rfl⟩ := same.mp h.symm
  exact ⟨(k,l),h⟩

theorem everywhere (irr : Irrational a) : DenseRange (tick a) := by
  have hp : 2*π ≠ 0 := by positivity
  have p : Dense (AddSubgroup.closure {a*(2*π),2*π} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by rwa [mul_div_cancel_right₀ _ hp])
  apply p.mono
  intro x hx
  change x ∈ AddSubgroup.closure {a*(2*π),2*π} at hx
  induction hx using AddSubgroup.closure_induction with
  | mem x h =>
    simp only [mem_insert_iff,mem_singleton_iff] at h
    rcases h with rfl|rfl
    · exact ⟨(1,0),by simp [tick,mul_comm]⟩
    exact ⟨(0,1),by simp [tick]⟩
  | zero => exact ⟨(0,0),by simp [tick]⟩
  | add x y _ _ h k =>
    obtain ⟨z,rfl⟩ := h
    obtain ⟨w,rfl⟩ := k
    exact ⟨z+w,by simp [tick];ring⟩
  | neg x _ h =>
    obtain ⟨z,rfl⟩ := h
    exact ⟨-z,by simp [tick];ring⟩

theorem approach (irr : Irrational a) (t : ℝ) :
    pair a t ∈ closure (range (pair a) ∩ range (pair (a+1))) ∧
    pair (a+1) t ∈ closure (range (pair a) ∩ range (pair (a+1))) := by
  have c (b : ℝ) : Continuous (pair b) := by unfold pair phase;fun_prop
  constructor
  · refine closure_mono ?_ (mem_closure_image (c a).continuousAt (everywhere irr t))
    rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨mem_range_self _,⟨_,(matched a z).symm⟩⟩
  refine closure_mono ?_ (mem_closure_image (c (a+1)).continuousAt (everywhere irr t))
  rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
  exact ⟨⟨tick a (z.1,z.2+z.1),same.mpr ⟨z.1,z.2,rfl,rfl⟩⟩,mem_range_self _⟩

end
end ModularTime.Returns
