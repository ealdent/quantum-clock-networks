import TorusSharpFreeBase

/-! # Neutral shear ladders, adjointness and all cross-mode commutators -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick (basis basis_left)
open AntiWick.Infinite (AllMode AllOcc neutral momentum ket ket_unit vacuum)
open NormalField (Op move)
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

def mode (i : Fin 5) : AllMode := .inl i

theorem momentum_mode (i : Fin 5) (μ : AllOcc) :
    momentum (mode i ::ₘ μ) = momentum μ := by
  funext r
  simp [momentum,mode,AntiWick.Infinite.component]

def up (i : Fin 5) (μ : Occ) : Occ :=
  ⟨mode i ::ₘ μ.val,(momentum_mode i μ.val).trans μ.property⟩

def down (i : Fin 5) (μ : Occ) : Occ :=
  ⟨μ.val.erase (mode i),by
    by_cases hm : mode i ∈ μ.val
    · rw [← momentum_mode i,Multiset.cons_erase hm,μ.property]
    · rw [Multiset.erase_of_notMem hm,μ.property]⟩

def num (i : Fin 5) (μ : Occ) : ℕ := μ.val.count (mode i)

theorem down_up (i : Fin 5) (μ : Occ) : down i (up i μ) = μ :=
  Subtype.ext (Multiset.erase_cons_head _ _)

theorem up_down (i : Fin 5) (μ : Occ) (h : mode i ∈ μ.val) : up i (down i μ) = μ :=
  Subtype.ext (Multiset.cons_erase h)

theorem num_up (i : Fin 5) (μ : Occ) : num i (up i μ) = num i μ + 1 :=
  Multiset.count_cons_self _ _

theorem num_down (i : Fin 5) (μ : Occ) : num i (down i μ) = num i μ - 1 :=
  Multiset.count_erase_self _ _

theorem up_ne_down (i : Fin 5) (μ : Occ) : up i μ ≠ down i μ := by
  intro he
  have h := congrArg (num i) he
  rw [num_up,num_down] at h
  omega

theorem up_injective (i : Fin 5) : Function.Injective (up i) :=
  Function.LeftInverse.injective (down_up i)

theorem num_zero {i : Fin 5} {μ : Occ} (hm : mode i ∉ μ.val) : num i μ = 0 :=
  Multiset.count_eq_zero_of_notMem hm

private theorem mode_ne {i k : Fin 5} (h : i ≠ k) : mode i ≠ mode k :=
  fun e => h (Sum.inl.inj e)

theorem num_up_ne {i k : Fin 5} (h : i ≠ k) (μ : Occ) : num i (up k μ) = num i μ :=
  Multiset.count_cons_of_ne (mode_ne h) _

theorem num_down_ne {i k : Fin 5} (h : i ≠ k) (μ : Occ) : num i (down k μ) = num i μ :=
  Multiset.count_erase_of_ne (mode_ne h) _

def amp (n : ℕ) : ℂ := (Real.sqrt (n : ℝ) : ℂ)

theorem amp_sq (n : ℕ) : amp n * amp n = (n : ℂ) := by
  rw [amp,← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast]

@[simp] theorem amp_zero : amp 0 = 0 := by simp [amp]
@[simp] theorem amp_one : amp 1 = 1 := by simp [amp]
@[simp] theorem conj_amp (n : ℕ) : conj (amp n) = amp n := Complex.conj_ofReal _

def raise (i : Fin 5) : Op D :=
  Finsupp.linearCombination ℂ fun μ : Occ => amp (num i μ + 1) • e (up i μ)

def lower (i : Fin 5) : Op D :=
  Finsupp.linearCombination ℂ fun μ : Occ => amp (num i μ) • e (down i μ)

theorem raise_e (i : Fin 5) (μ : Occ) :
    raise i (e μ) = amp (num i μ + 1) • e (up i μ) := by
  rw [raise,e,Finsupp.linearCombination_single,one_smul]

theorem lower_e (i : Fin 5) (μ : Occ) :
    lower i (e μ) = amp (num i μ) • e (down i μ) := by
  rw [lower,e,Finsupp.linearCombination_single,one_smul]

theorem lower_up (i : Fin 5) (μ : Occ) :
    lower i (e (up i μ)) = amp (num i μ + 1) • e μ := by
  rw [lower_e,num_up,down_up]

theorem lower_absent {i : Fin 5} {μ : Occ} (h : mode i ∉ μ.val) : lower i (e μ) = 0 := by
  rw [lower_e,num_zero h,amp_zero,zero_smul]

theorem adjoint (i : Fin 5) : Adj (raise i) (lower i) := by
  apply adj_of_e
  intro μ ν
  by_cases hm : mode i ∈ ν.val
  · obtain ⟨ξ,rfl⟩ : ∃ ξ, ν = up i ξ := ⟨_,(up_down _ _ hm).symm⟩
    rw [raise_e,lower_up,map_smul,map_smul,inner_smul_left,inner_smul_right,conj_amp,
      inner_e,inner_e]
    simp only [(up_injective i).eq_iff]
    split
    · subst ξ; rfl
    · simp
  · have hn : up i μ ≠ ν := by
      intro he
      apply hm
      rw [← he]
      exact Multiset.mem_cons_self _ _
    rw [lower_absent hm,raise_e,map_smul,inner_smul_left,inner_e,if_neg hn,mul_zero,
      map_zero,inner_zero_right]

theorem lower_raise_e (i : Fin 5) (μ : Occ) :
    lower i (raise i (e μ)) = ((num i μ : ℂ) + 1) • e μ := by
  rw [raise_e,map_smul,lower_up,smul_smul,amp_sq,Nat.cast_add,Nat.cast_one]

theorem raise_lower_e (i : Fin 5) (μ : Occ) :
    raise i (lower i (e μ)) = (num i μ : ℂ) • e μ := by
  by_cases hm : mode i ∈ μ.val
  · obtain ⟨ξ,rfl⟩ : ∃ ξ, μ = up i ξ := ⟨_,(up_down _ _ hm).symm⟩
    rw [lower_up,map_smul,raise_e,smul_smul,amp_sq,num_up]
  · rw [lower_absent hm,map_zero,num_zero hm,Nat.cast_zero,zero_smul]

theorem lower_raise (i : Fin 5) : lower i * raise i = raise i * lower i + 1 := by
  apply op_ext
  intro μ
  rw [LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,
    lower_raise_e,raise_lower_e,add_smul,one_smul,Module.End.one_apply]

theorem lower_raise_ne {i k : Fin 5} (h : i ≠ k) : lower i * raise k = raise k * lower i := by
  apply op_ext
  intro μ
  have hc : down i (up k μ) = up k (down i μ) :=
    Subtype.ext (Multiset.erase_cons_tail _ (mode_ne h.symm))
  rw [Module.End.mul_apply,Module.End.mul_apply,raise_e,map_smul,lower_e,num_up_ne h,hc,
    lower_e,map_smul,raise_e,num_down_ne (Ne.symm h),smul_comm]

theorem lower_comm (i k : Fin 5) : lower i * lower k = lower k * lower i := by
  by_cases h : i = k
  · rw [h]
  apply op_ext
  intro μ
  have hc : down i (down k μ) = down k (down i μ) := Subtype.ext (Multiset.erase_comm _ _ _)
  rw [Module.End.mul_apply,Module.End.mul_apply,lower_e,map_smul,lower_e,num_down_ne h,hc,
    lower_e,map_smul,lower_e,num_down_ne (Ne.symm h),smul_comm]

theorem raise_comm (i k : Fin 5) : raise i * raise k = raise k * raise i := by
  by_cases h : i = k
  · rw [h]
  apply op_ext
  intro μ
  have hc : up i (up k μ) = up k (up i μ) := Subtype.ext (Multiset.cons_swap _ _ _)
  rw [Module.End.mul_apply,Module.End.mul_apply,raise_e,map_smul,raise_e,num_up_ne h,hc,
    raise_e,map_smul,raise_e,num_up_ne (Ne.symm h),smul_comm]

#print axioms adjoint
#print axioms lower_raise
#print axioms lower_raise_ne
#print axioms lower_comm
#print axioms raise_comm

end ADM.Quantum.Sharp.Free
