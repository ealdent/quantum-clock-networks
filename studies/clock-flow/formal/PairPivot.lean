import ClockFlow.PairAccess

/-! A complex two-row elimination and the conditions for leaving
already fixed columns alone. -/
noncomputable section
namespace ClockFlow.TwoSite
open Matrix Finset Rungs Cells
open scoped ComplexConjugate

def rotation (a b : ℂ) : Qubit := Matrix.of fun i j =>
  if i then (if j then a else -b) else (if j then conj b else conj a)

theorem rotate_norm (a b : ℂ) (h : a*conj a+b*conj b=1) : Reversible (rotation a b) := by
  constructor <;> apply Matrix.ext <;> intro i j <;> cases i <;> cases j <;>
    simp [rotation,mul_apply] <;> first | ring1 | linear_combination h

theorem eliminate (x y : ℂ) : ∃ U : Qubit, Reversible U ∧ U true false*x+U true true*y=0 := by
  by_cases e : y=0
  · exact ⟨1,rev_one,by simp [e]⟩
  let d := Real.sqrt (‖x‖^2+‖y‖^2)
  have p : 0<d := by unfold d; positivity
  have z : (d:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.ne'
  have h : (d:ℂ)^2 = x*conj x+y*conj y := by
    simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_add,
      ← Complex.ofReal_pow,d,Real.sq_sqrt (by positivity : 0 ≤ ‖x‖^2+‖y‖^2)]
  refine ⟨rotation (x/d) (y/d),rotate_norm _ _ ?_,?_⟩
  · simp only [map_div₀,Complex.conj_ofReal]
    field_simp
    exact h.symm
  simp [rotation]
  ring

variable {I : Type*} [DecidableEq I] [Fintype I]

def Fixed (U : Local I) (j : I) := ∀ i, U i j = if i=j then 1 else 0

theorem fixed_mul {U V : Local I} {j : I} (h : Fixed U j) (g : Fixed V j) :
    Fixed (U*V) j := by
  intro i
  simp only [mul_apply,g _,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true,h i]

theorem fixed_row {U : Local I} {j : I} (h : Reversible U) (g : Fixed U j) (a : I) :
    U j a = if j=a then 1 else 0 := by
  have q := congrArg (fun M : Local I => M j a) h.1
  simpa [mul_apply,g _,ite_mul,Matrix.one_apply] using q

omit [Fintype I] in
theorem fixed_plane {a b j : I} (h : j≠a) (g : j≠b) (U : Qubit) : Fixed (plane a b U) j := by
  intro i
  by_cases x : i=a
  · subst i; simp [plane,Ne.symm h,Ne.symm g]
  by_cases y : i=b
  · subst i; simp [plane,Ne.symm h,Ne.symm g]
  simp [plane,x,y]

theorem concentrated {U : Local I} (r : Reversible U) (a : I) (z : ∀ i, i≠a → U i a=0) :
    conj (U a a)*U a a=1 := by
  have h := congrArg (fun M : Local I => M a a) r.1
  simp only [mul_apply,conjTranspose_apply,one_apply_eq] at h
  rw [sum_eq_single a] at h
  · exact h
  · intro j _ n; rw [z j n,mul_zero]
  · simp

def adjust (z : ℂ) : Qubit := diagonal fun b => if b then 1 else conj z

theorem adjust_rev {z : ℂ} (h : conj z*z=1) : Reversible (adjust z) := by
  have u : z*conj z=1 := (mul_comm _ _).trans h
  constructor <;> apply Matrix.ext <;> intro i j <;> cases i <;> cases j <;>
    simp [adjust,mul_apply,h,u]

omit [Fintype I] in
theorem phase_entry (a b : I) (d : a≠b) (z : ℂ) (i j : I) :
    plane a b (adjust z) i j = if i=j then (if i=a then conj z else 1) else 0 := by
  by_cases e : i=a
  · subst i; simp [plane,adjust]
  by_cases f : i=b
  · subst i; simp [plane,adjust,Ne.symm d]
  simp [plane,e,f]

end ClockFlow.TwoSite
