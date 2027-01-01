import ClockFlow.MixGates

/-! A reachable column permits a phase change about its ray,
by conjugating a single-coordinate phase. -/
noncomputable section
namespace ClockFlow.Mixing
open Matrix Finset Cells TwoSite
open scoped ComplexConjugate
variable {I : Type*} [DecidableEq I] [Fintype I]
variable {C : Kit I} {U V : Local I} {v : I → ℂ} {i j : I} {z : ℂ}

def column (C : Kit I) (v : I → ℂ) :=
  ∃ (U : Local I) (k : I), Made C U ∧ ∀ a, U a k=v a

def shift (v : I → ℂ) (z : ℂ) : Local I :=
  Matrix.of fun a b => (1 : Local I) a b + (z-1)*v a*conj (v b)

theorem column.normalized (h : column C v) : Flux.bracket v v = 1 := by
  obtain ⟨U,k,u,w⟩ := h
  have p := congrArg (fun A : Local I => A k k) u.unit.1
  simpa [Matrix.mul_apply,w,Flux.bracket] using p

theorem column.total (h : column C v) : ∑ i, Complex.normSq (v i)=1 := by
  apply Complex.ofReal_injective
  simpa [Flux.bracket,← Complex.normSq_eq_conj_mul_self] using h.normalized

theorem column.move (h : column C v) (g : Made C U) : column C (U *ᵥ v) := by
  obtain ⟨V,k,u,w⟩ := h
  exact ⟨_,k,g.mul u,fun a => by simp [Matrix.mul_apply,Matrix.mulVec,dotProduct,w]⟩

theorem column.turn (h : column C v) (p : Complex.normSq z=1) : Made C (shift v z) := by
  obtain ⟨U,k,u,w⟩ := h
  have d : U * mask k z * Uᴴ = shift v z := by
    ext a b : 1
    have e : (1 : Local I) a b = ∑ x, U a x * conj (U b x) := by
      rw [← u.unit.2]
      rfl
    rw [Matrix.mul_apply,shift,of_apply,e]
    have q : (z-1)*v a*conj (v b) =
        ∑ l : I, if l=k then (z-1)*v a*conj (v b) else 0 := by simp
    rw [q,← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    by_cases m : l=k
    · subst l
      simp [mask,mul_diagonal,w]
      ring
    simp [mask,mul_diagonal,m]
  exact d ▸ (u.mul (.phase k p)).mul u.adj

theorem shift_action (v w : I → ℂ) (z : ℂ) (a : I) :
    (shift v z *ᵥ w) a = w a + (z-1)*v a*Flux.bracket v w := by
  simp [shift,mulVec,dotProduct,one_apply,Flux.bracket,add_mul,sum_add_distrib,
    ite_mul,mul_sum,mul_assoc]

omit [Fintype I] in
theorem shift_entry (v : I → ℂ) (z : ℂ) (i j : I) :
    shift v z i j = (if i=j then 1 else 0) + (z-1)*v i*conj (v j) := by
  rw [shift,of_apply,one_apply]

end ClockFlow.Mixing
