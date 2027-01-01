import ClockFlow.RayLocal

/-! Static inputs to the selection rule may contain arbitrarily many
noncommuting operators. What matters is a common reducing ray. -/
noncomputable section
namespace ClockFlow.PhaseOrbit
open Static Finset Filter Topology
variable {I A B S D : Type*} [Fintype I] [Fintype A] [Fintype B]
    [DecidableEq I] [DecidableEq A] [DecidableEq B] [Finite S]

def reduceAt (X : I → I → ℂ) (i : I) : Prop :=
  ∀ j, i ≠ j → X i j = 0 ∧ X j i = 0

def turnOp (X : I → I → ℂ) (θ : I → ℝ) (j k : I) :=
  phase (θ j-θ k) * X j k

omit [Fintype I] in
theorem fixed {X : I → I → ℂ} {i : I} (h : reduceAt X i) (t : ℝ) :
    turnOp X (ray i t) = X := by
  funext j k
  by_cases a : i=j
  · subst j
    by_cases b : i=k
    · subst k; simp [turnOp,phase]
    simp [turnOp,(h k b).1]
  by_cases b : i=k
  · subst k; simp [turnOp,(h j a).2]
  simp [turnOp,ray,a,b,phase]

variable (T : Basis I A B)

omit [DecidableEq I] in
theorem coeff_floor (a : 2 ≤ Fintype.card A) (b : 2 ≤ Fintype.card B) (i : I) :
    1 / (2 * (Fintype.card I:ℝ)) ≤ coeff T i := by
  obtain ⟨p,_⟩ := Basis.positive a b T.dim
  have u : (2:ℝ) ≤ Fintype.card A := by exact_mod_cast a
  have v : (2:ℝ) ≤ Fintype.card B := by exact_mod_cast b
  have n : (Fintype.card I:ℝ)=Fintype.card A*Fintype.card B := by exact_mod_cast T.dim
  rw [coeff,div_le_div_iff₀ (by positivity) (by positivity),one_mul,pow_two,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ p.le
  rw [n]
  nlinarith only [sq_nonneg (1-T.part (i,i)),sub_nonneg.mpr u,sub_nonneg.mpr v,
    mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr v)]

theorem common_ray (a : 2 ≤ Fintype.card A) (b : 2 ≤ Fintype.card B)
    (R : S → Panel I) (i : I) (X : D → I → I → ℂ)
    (common : ∀ d, reduceAt (X d) i)
    (natural : ∀ θ, (∀ d, turnOp (X d) θ = X d) → ∃ s, turn T.panel θ = R s) : False := by
  have cover : ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ s, gapSq (turn T.panel (ray i t)) (R s) ≤ 0*chord t := by
    apply Eventually.of_forall
    intro t
    obtain ⟨s,e⟩ := natural (ray i t) (fun d => fixed (common d) t)
    exact ⟨s,by simp [e,gapSq]⟩
  have w := (coeff_floor T a b i).trans (local_lower T a b R i 0 cover)
  have p := (Basis.positive a b T.dim).1
  exact (by positivity : 0 < 1 / (2 * (Fintype.card I:ℝ))).not_ge w

def touch (X : I → I → ℂ) (i : I) :=
  (∑ j, if i=j then 0 else ‖X i j‖^2) + ∑ j, if j=i then 0 else ‖X j i‖^2

theorem total_touch (X : I → I → ℂ) : ∑ i, touch X i = 2*off X := by
  simp only [touch,sum_add_distrib,off,two_mul]
  conv_lhs => rhs; rw [sum_comm]

omit [Fintype I] in
theorem move_entry (X : I → I → ℂ) (i : I) (t : ℝ) (j k : I) :
    ‖turnOp X (ray i t) j k-X j k‖^2 =
    ((if i=j then (if j=k then 0 else ‖X j k‖^2) else 0) +
      (if i=k then (if j=k then 0 else ‖X j k‖^2) else 0)) * chord t := by
  have zero : phase 0 = 1 := by simp [phase]
  have opp : ‖phase (-t) - 1‖ = ‖phase t - 1‖ := by simpa [zero] using opposite t 0
  rw [turnOp,← sub_one_mul,norm_mul,mul_pow,mul_comm]
  by_cases d : j=k
  · subst k; simp [zero]
  by_cases a : i=j
  · subst j; simp [ray,d,chord,zero]
  by_cases b : i=k
  · subst k; simp [ray,d,a,chord,zero,opp]
  simp [ray,a,b,zero]

theorem cost_ray (X : I → I → ℂ) (i : I) (t : ℝ) :
    phaseChange X (ray i t) = touch X i * chord t := by
  change (∑ j, ∑ k, ‖turnOp X (ray i t) j k - X j k‖^2) = _
  simp only [move_entry,← sum_mul,sum_add_distrib,sum_ite_irrel,sum_const_zero,
    sum_ite_eq,mem_univ,if_true,touch]

end ClockFlow.PhaseOrbit
