import SliceWaveSharpPacket
import TorusAntiWickState

/-! # Number-bounded vectors with unrestricted momentum support -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick (Fock basis basis_left)
namespace Particles

abbrev Occ := Multiset Momentum
abbrev H := Fock Momentum

def Below (N : ℕ) (f : Occ → ℂ) : Prop := ∀ μ, N < μ.card → f μ = 0

def domain : Submodule ℂ H where
  carrier := {x | ∃ N, Below N x}
  zero_mem' := ⟨0,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨n,hx⟩ ⟨m,hy⟩
    refine ⟨max n m,fun μ hμ => ?_⟩
    change x μ + y μ = 0
    rw [hx _ (lt_of_le_of_lt (le_max_left _ _) hμ),
      hy _ (lt_of_le_of_lt (le_max_right _ _) hμ),add_zero]
  smul_mem' := by
    rintro c x ⟨n,hx⟩
    refine ⟨n,fun μ hμ => ?_⟩
    change c * x μ = 0
    rw [hx _ hμ,mul_zero]

abbrev D := ↥domain
abbrev j : D →ₗᵢ[ℂ] H := domain.subtypeₗᵢ
abbrev Op := Module.End ℂ D

theorem val_ext {x y : D} (h : ∀ μ : Occ, j x μ = j y μ) : x = y :=
  j.injective (lp.ext (funext h))

theorem below (x : D) : ∃ N, Below N (j x) := x.property

theorem mass_sum (x : H) : HasSum (fun μ => ‖x μ‖^2) (‖x‖^2) := by
  simpa using lp.hasSum_norm (p:=2) (by norm_num) x

theorem eval_continuous (μ : Occ) : Continuous (fun x : H => x μ) := by
  simp_rw [← basis_left]
  exact continuous_const.inner continuous_id

theorem below_closed (N : ℕ) : IsClosed {x : H | Below N x} := by
  simp only [Below,setOf_forall]
  exact isClosed_iInter fun μ => isClosed_iInter fun _ =>
    isClosed_eq (eval_continuous μ) continuous_const

def vec (f : Occ → ℂ) (hs : Summable fun μ => ‖f μ‖^2) {N : ℕ} (hn : Below N f) : D :=
  ⟨⟨f,memℓp_gen (by simpa using hs)⟩,N,hn⟩

def ket (μ : Occ) : D :=
  ⟨basis Momentum μ,μ.card,fun ν hν => by
    rw [← basis_left,orthonormal_iff_ite.mp (basis Momentum).orthonormal,
      if_neg (show ν ≠ μ from fun e => hν.ne (congrArg Multiset.card e.symm))]⟩

theorem ket_unit (μ : Occ) : ‖j (ket μ)‖ = 1 := (basis Momentum).orthonormal.norm_eq_one _

theorem ket_coeff (μ ν : Occ) : j (ket μ) ν = if ν = μ then 1 else 0 := by
  change basis Momentum μ ν = _
  rw [← basis_left,orthonormal_iff_ite.mp (basis Momentum).orthonormal]

theorem dense : DenseRange j := by
  have ho : domainᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    rw [Submodule.mem_bot]
    apply lp.ext
    funext μ
    exact (basis_left μ v).symm.trans ((domain.mem_orthogonal v).mp hv _ (ket μ).property)
  intro x
  rw [show range j = (domain : Set H) from Subtype.range_val,
    ← Submodule.topologicalClosure_coe,← domain.orthogonal_orthogonal_eq_closure,
    ho,Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

def amp (n : ℕ) := (Real.sqrt (n:ℝ) : ℂ)

theorem amp_sq (n : ℕ) : amp n * amp n = (n:ℂ) := by
  rw [amp,← Complex.ofReal_mul,Real.mul_self_sqrt (by positivity),Complex.ofReal_natCast]

@[simp] theorem amp_zero : amp 0 = 0 := by simp [amp]
@[simp] theorem amp_one : amp 1 = 1 := by simp [amp]
@[simp] theorem conj_amp (n : ℕ) : conj (amp n) = amp n := Complex.conj_ofReal _

theorem amp_norm (n : ℕ) : ‖amp n‖^2 = (n:ℝ) := by
  rw [amp,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity)]

theorem inj (k : Momentum) : Function.Injective (fun μ : Occ => k ::ₘ μ) :=
  Function.LeftInverse.injective (g:=fun μ => μ.erase k) fun _ => Multiset.erase_cons_head _ _

theorem absent (k : Momentum) (μ : Occ) (h : μ ∉ range (fun μ : Occ => k ::ₘ μ)) :
    μ.count k = 0 :=
  Multiset.count_eq_zero_of_notMem fun hh => h ⟨_,Multiset.cons_erase hh⟩

#print axioms dense
#print axioms mass_sum
end Particles
end ADM.Slice.WaveSharp
