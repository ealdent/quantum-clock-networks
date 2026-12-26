import ClockFlow.RelativeCover

/-! At the minimum reference size a fixed-charge isometry
covering all labels is just the pairing followed by a choice of input basis. -/
noncomputable section
namespace ClockFlow.RelativeCode
open Matrix Finset Meter Flux GroundRelation
open scoped ComplexOrder ComplexConjugate
variable {I L : Type*} [Fintype I] [Fintype L] [DecidableEq I] [DecidableEq L]
  {e : I → ℝ} {f : L → ℝ} {c : I → L}

variable {T : Matrix (L × I) I ℂ}

theorem price (e : I → ℝ) :
    ∃ T : Matrix (Set.range e × I) I ℂ, Tᴴ*T=1 ∧
      energy (matchCharge e (fun l : Set.range e => l.val)) * T = 0 ∧ covers T :=
  ⟨pair (Set.rangeFactorization e),pair_iso _,fixed_charge (fun _ => rfl),pair_covers _⟩

theorem saturated (m : ∀ i, e i = f (c i)) (a : Function.Injective f)
    (z : energy (matchCharge e f) * T = 0) : side (pair c) * T = T := by
  rw [legal_cells m a]
  ext x i : 1
  rw [diagonal_mul]
  by_cases b : matchCharge e f x=0
  · rw [if_pos b,one_mul]
  have k := congrArg (fun V : Matrix (L × I) I ℂ => V x i) z
  rw [energy] at k
  simp only [diagonal_mul,zero_apply,mul_eq_zero,Complex.ofReal_eq_zero] at k
  rw [if_neg b,zero_mul,k.resolve_left b]

theorem rigidity (m : ∀ i, e i = f (c i)) (a : Function.Injective f)
    (z : energy (matchCharge e f) * T = 0) (h : Tᴴ*T=1) :
    ∃! U : Obs I, Reversible U ∧ T = pair c * U := by
  have s := saturated m a z
  have b : ((pair c)ᴴ*T)ᴴ * ((pair c)ᴴ*T) = 1 := by
    rw [conjTranspose_mul,conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc (pair c),← side,s,h]
  refine ⟨(pair c)ᴴ*T,⟨⟨b,Matrix.mul_eq_one_comm.mp b⟩,?_⟩,?_⟩
  · rw [← Matrix.mul_assoc,← side,s]
  rintro V ⟨_,v⟩
  rw [v,← Matrix.mul_assoc,pair_iso,Matrix.one_mul]

theorem smallest (z : energy (matchCharge e f) * T = 0) (h : Tᴴ*T=1)
    (u : covers T) (n : Fintype.card (Set.range e) = Fintype.card L) :
    ∃ c : I → L, (∀ i, e i = f (c i)) ∧ ∃! U : Obs I, Reversible U ∧ T = pair c * U := by
  obtain ⟨l,m⟩ := needs z u
  exact ⟨l,m,rigidity m (full_levels m n) z h⟩

end ClockFlow.RelativeCode
