import TorusSharpDomain
import TorusSharpGraph
import TorusOccupationMoment

/-! # The normalized creation fluctuation of a neutral annihilation eigenvector -/
noncomputable section
namespace ADM.Quantum.Sharp.Free
open Filter MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open AntiWick.Infinite (AllMode AllOcc Space neutral ket law matrix coeff momentum analyze)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000

open AntiWick.Infinite.Occupation (raised raised_sq fock_mass)

/-- Annihilation eigenvector condition, tested in every neutral occupation. -/
def EigenSlot (i : Fin 5) (z : ℂ) (x : ↥neutral) : Prop :=
  ∀ μ : Occ, amp (num i μ + 1) * x.val (up i μ).val = z * x.val μ.val

variable {i : Fin 5} {z : ℂ} {x : ↥neutral}

private theorem bump_inj (i : Fin 5) :
    Function.Injective (fun μ : AllOcc => mode i ::ₘ μ) :=
  fun _ _ => (Multiset.cons_inj_right _).mp

private theorem bump_miss {μ : AllOcc} (h : μ ∉ Set.range (fun ν : AllOcc => mode i ::ₘ ν)) :
    mode i ∉ μ := fun hm => h ⟨_,Multiset.cons_erase hm⟩

theorem EigenSlot.full (he : EigenSlot i z x) (μ : AllOcc) :
    amp (μ.count (mode i) + 1) * x.val (mode i ::ₘ μ) = z * x.val μ := by
  by_cases hm : momentum μ = 0
  · exact he ⟨μ,hm⟩
  rw [x.property μ hm,x.property (mode i ::ₘ μ) (by rwa [momentum_mode]),mul_zero,mul_zero]

/-- Finiteness of this one mode's occupation is a consequence, not a domain hypothesis. -/
theorem EigenSlot.mean (he : EigenSlot i z x) (hx : ‖x‖ = 1) :
    HasSum (fun μ : AllOcc => (μ.count (mode i) : ℝ) * ‖x.val μ‖^2) (‖z‖^2) := by
  have hz (μ : AllOcc) (hm : μ ∉ Set.range fun ν => mode i ::ₘ ν) :
      (μ.count (mode i) : ℝ) * ‖x.val μ‖^2 = 0 := by
    simp [Multiset.count_eq_zero_of_notMem (bump_miss hm)]
  apply ((bump_inj i).hasSum_iff hz).mp
  have h := (fock_mass x.val).mul_left (‖z‖^2)
  rw [Submodule.norm_coe,hx,one_pow,mul_one] at h
  refine h.congr_fun fun μ => ?_
  have k := congrArg (fun w : ℂ => ‖w‖^2) (he.full μ)
  simp only [norm_mul,mul_pow,amp,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (Nat.cast_nonneg _)] at k
  simpa only [Function.comp_apply,Multiset.count_cons_self] using k

/-- The actual raised ket is still neutral, with the expected graph norm. -/
theorem EigenSlot.creator (he : EigenSlot i z x) (hx : ‖x‖ = 1) :
    ∃ y : ↥neutral, ‖y‖^2 = 1 + ‖z‖^2 ∧
      ∀ μ : AllOcc, y.val μ = amp (μ.count (mode i)) * x.val (μ.erase (mode i)) := by
  let f (μ : AllOcc) := amp (μ.count (mode i)) * x.val (μ.erase (mode i))
  have hf (μ : AllOcc) : f (mode i ::ₘ μ) = raised (mode i) x.val μ := by
    simp only [f,Multiset.erase_cons_head,Multiset.count_cons_self,amp,Nat.cast_add,
      Nat.cast_one,raised]
  have hz (μ : AllOcc) (hm : μ ∉ Set.range fun ν => mode i ::ₘ ν) : ‖f μ‖^2 = 0 := by
    simp [f,Multiset.count_eq_zero_of_notMem (bump_miss hm)]
  have hs : HasSum (fun μ => ‖f μ‖^2) (1+‖z‖^2) := by
    apply ((bump_inj i).hasSum_iff hz).mp
    have h := (fock_mass x.val).add (he.mean hx)
    rw [Submodule.norm_coe,hx,one_pow] at h
    refine h.congr_fun fun μ => ?_
    change ‖f (mode i ::ₘ μ)‖^2 = _
    rw [hf,raised_sq]
  let y : Space := ⟨f,memℓp_gen (by simpa using hs.summable)⟩
  have hy : y ∈ neutral := by
    intro μ hm
    by_cases e : mode i ∈ μ
    · have hk : momentum (μ.erase (mode i)) ≠ 0 := by
        rwa [← momentum_mode i,Multiset.cons_erase e]
      change f μ = 0
      simp only [f,x.property _ hk,mul_zero]
    change f μ = 0
    simp [f,Multiset.count_eq_zero_of_notMem e]
  exact ⟨⟨y,hy⟩,(fock_mass y).unique hs,fun _ => rfl⟩

variable {y : ↥neutral}

/-- On these eigenvectors the raised ket has deterministic overlap with the input. -/
theorem EigenSlot.overlap (he : EigenSlot i z x) (hx : ‖x‖ = 1)
    (hy : ∀ μ : AllOcc, y.val μ = amp (μ.count (mode i)) * x.val (μ.erase (mode i))) :
    ⟪x,y⟫_ℂ = conj z := by
  have hz (μ : AllOcc) (hm : μ ∉ Set.range fun ν => mode i ::ₘ ν) :
      ⟪x.val μ,y.val μ⟫_ℂ = 0 := by
    simp [hy,Multiset.count_eq_zero_of_notMem (bump_miss hm)]
  have h := ((bump_inj i).hasSum_iff hz).mpr (lp.hasSum_inner (𝕜:=ℂ) x.val y.val)
  have h' := (lp.hasSum_inner (𝕜:=ℂ) x.val x.val).mul_left (conj z)
  rw [inner_self_eq_norm_sq_to_K,Submodule.norm_coe,hx,RCLike.ofReal_one,one_pow,mul_one] at h'
  refine h.unique (h'.congr_fun fun μ => ?_)
  change ⟪x.val (mode i ::ₘ μ),y.val (mode i ::ₘ μ)⟫_ℂ =
    conj z * ⟪x.val μ,x.val μ⟫_ℂ
  have e := congrArg (starRingEnd ℂ) (he.full μ)
  rw [map_mul,conj_amp,map_mul] at e
  rw [RCLike.inner_apply,RCLike.inner_apply,hy,Multiset.erase_cons_head,
    Multiset.count_cons_self]
  linear_combination x.val μ * e

#print axioms EigenSlot.full
#print axioms EigenSlot.mean
#print axioms EigenSlot.creator
#print axioms EigenSlot.overlap
end ADM.Quantum.Sharp.Free
