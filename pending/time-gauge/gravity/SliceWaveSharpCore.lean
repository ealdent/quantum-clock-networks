import SliceWaveSharpCompress
import SliceLocalForm

/-! # Exact one-vector matches on the full dense physical finite-particle space -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick (Fock basis basis_left)
namespace Particles

open scoped InnerProduct
open LocalAction.Torus (chord)
variable {δ r t : ℝ}

def core : Submodule ℂ E := domain.comap J.toLinearMap

abbrev C := ↥core
def vector (u : C) : D := ⟨J u.val,u.property⟩

theorem vector_neutral (u : C) : j (vector u) ∈ neutral := u.val.property

theorem ket_neutral (μ : Occ) (hm : μ.sum = 0) : j (ket μ) ∈ neutral := by
  intro ν hn
  rw [ket_coeff,if_neg (show ν ≠ μ from fun h => hn (h.symm ▸ hm))]

def ground : C := ⟨⟨j vacuum,ket_neutral 0 rfl⟩,vacuum.property⟩

theorem ground_unit : ‖ground.val‖ = 1 := vacuum_norm

theorem core_dense : Dense (core : Set E) := by
  have ho : coreᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    rw [Submodule.mem_bot]
    apply J.injective
    rw [map_zero]
    apply lp.ext
    funext μ
    by_cases hm : μ.sum = 0
    · exact (basis_left μ (J v)).symm.trans ((core.mem_orthogonal v).mp hv
        ⟨j (ket μ),ket_neutral μ hm⟩ (ket μ).property)
    exact v.property μ hm
  intro v
  rw [← Submodule.topologicalClosure_coe,← core.orthogonal_orthogonal_eq_closure,
    ho,Submodule.bot_orthogonal_eq_top]
  exact Submodule.mem_top

def signal (t : ℝ) (u : C) : E :=
  ⟨j (oscillator t (vector u)),oscillator_neutral (vector_neutral u) t⟩

def output (t δ : ℝ) (x : X) (u : C) : H := j (wave δ t x (vector u))

theorem signal_projection (hd : 0 < δ) (hu : δ ≤ 1) (t : ℝ) (x : X) (u : C) :
    project (output t δ x u) = signal t u := compress hd hu (vector_neutral u) t x

theorem signal_form (r t : ℝ) (u v : C) :
    ⟪signal r u,signal t v⟫_ℂ - ⟪signal t u,signal r v⟫_ℂ =
      Complex.I * (Real.sin (t-r):ℂ) * ⟪u.val,v.val⟫_ℂ :=
  oscillator_form r t (vector u) (vector v)

theorem signal_norm (r t : ℝ) (u : C) :
    ‖⟪signal r u,signal t u⟫_ℂ - ⟪signal t u,signal r u⟫_ℂ‖ =
      |Real.sin (t-r)| * ‖u.val‖^2 := by
  rw [signal_form,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)]

theorem signal_floor (h : |t-r| ≤ 1) (u : C) :
    (2/π * ‖u.val‖^2)*|t-r| ≤
      ‖⟪signal r u,signal t u⟫_ℂ - ⟪signal t u,signal r u⟫_ℂ‖ := by
  rw [signal_norm,mul_right_comm]
  exact mul_le_mul_of_nonneg_right (Real.mul_abs_le_abs_sin (h.trans
    (by linarith [Real.two_le_pi]))) (sq_nonneg _)

theorem output_move (r δ : ℝ) (u : C) (d x : X) :
    space d (output r δ x u) = output r δ (d+x) u := shift (vector_neutral u) _ _ _ _

theorem cone (u : C) (hd : 0 < |t-r|) (hu : |t-r| ≤ 1)
    (x : X) (hx : 3/2 * |t-r| < chord x 0) :
    ⟪output r |t-r| x u,output t |t-r| 0 u⟫_ℂ =
      ⟪output t |t-r| 0 u,output r |t-r| x u⟫_ℂ :=
  wave_form hd hu (x:=x) (y:=0) (t:=t) (r:=r) (by linarith) _ _

theorem exact_match (u : C) (hd : 0 < |t-r|) (hu : |t-r| ≤ 1) :
    LocalForm.Match J space (fun x => output r |t-r| x u) (output t |t-r| 0 u)
      (signal r u) (signal t u) (3/2) |t-r| 0 0 :=
  LocalForm.Match.of_exact (output_move r _ u) (cone u hd hu)
    (signal_projection hd hu _ _ _) (signal_projection hd hu _ _ _)

theorem every_budget (u : C) :
    ∃ C₀ : ℝ, ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ t x, ‖output t δ x u‖ ≤ C₀/δ := by
  obtain ⟨n,h⟩ := below (vector u)
  refine ⟨bound * Real.sqrt (toll n (vector u)),fun δ hd hu t x => ?_⟩
  have hb := bound_pos
  have he := wave_bound hd hu t x h
  have ht : 0 ≤ toll n (vector u) := by unfold toll; positivity
  refine le_of_sq_le_sq (he.trans_eq ?_) (by positivity)
  rw [div_pow,div_pow,mul_pow,Real.sq_sqrt ht]
  ring

#print axioms core_dense
#print axioms signal_form
#print axioms exact_match
#print axioms every_budget
end Particles
end ADM.Slice.WaveSharp
