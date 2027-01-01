import SliceWaveSharpNorm

/-! # The symmetric field, with no particle or momentum cutoff -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick (Fock basis basis_left)
namespace Particles

variable {a b : Momentum → ℂ} {N : ℕ} {x : D}

theorem trunc_limit (ha : Summable (fun k => ‖a k‖^2)) (x : D) :
    Tendsto (fun s => j (trunc s a x)) atTop (𝓝 (∑' k, term a k x)) := by
  simp only [trunc_apply]
  exact (term_sum ha x).hasSum

theorem trunc_below (hx : Below N (j x)) (s : Finset Momentum) (a : Momentum → ℂ) :
    Below (N+1) (j (trunc s a x)) := by
  rw [trunc_apply]
  intro μ hμ
  simp only [lp.coeFn_sum,Finset.sum_apply,term,lp.coeFn_add,lp.coeFn_smul,
    Pi.add_apply,Pi.smul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  have hr : j (raise k x) μ = 0 := raised_below k hx μ hμ
  have hl : j (lower k x) μ = 0 := lowered_below k hx μ (by omega)
  rw [hr,hl,smul_zero,smul_zero,zero_add]

theorem field_below (ha : Summable (fun k => ‖a k‖^2)) (hx : Below N (j x)) :
    Below (N+1) ((∑' k, term a k x) : H) :=
  (below_closed (N+1)).mem_of_tendsto (trunc_limit ha x)
    (Eventually.of_forall fun s => trunc_below hx s a)

def field (a : Momentum → ℂ) (ha : Summable fun k => ‖a k‖^2) : Op where
  toFun x := ⟨∑' k, term a k x, (below x).choose+1, field_below ha (below x).choose_spec⟩
  map_add' x y := by
    apply Subtype.ext
    exact tendsto_nhds_unique (trunc_limit ha (x+y)) (by
      simp only [map_add]
      exact (trunc_limit ha x).add (trunc_limit ha y))
  map_smul' c x := by
    apply Subtype.ext
    exact tendsto_nhds_unique (trunc_limit ha (c • x)) (by
      simp only [map_smul]
      exact tendsto_const_nhds.smul (trunc_limit ha x))

theorem field_limit (ha : Summable (fun k => ‖a k‖^2)) (x : D) :
    Tendsto (fun s => j (trunc s a x)) atTop (𝓝 (j (field a ha x))) := trunc_limit ha x

theorem field_norm (ha : Summable (fun k => ‖a k‖^2)) (hx : Below N (j x)) :
    ‖j (field a ha x)‖^2 ≤ (∑' k, ‖a k‖^2) * toll N x :=
  le_of_tendsto_of_tendsto' ((field_limit ha x).norm.pow 2)
    (ha.hasSum.mul_const (toll N x)) (fun s => trunc_bound hx s a)

theorem field_sym (ha : Summable (fun k => ‖a k‖^2)) (x y : D) :
    ⟪j (field a ha x),j y⟫_ℂ = ⟪j x,j (field a ha y)⟫_ℂ := by
  refine tendsto_nhds_unique ((field_limit ha x).inner (𝕜:=ℂ) (tendsto_const_nhds (x:=j y))) ?_
  simp_rw [sym]
  exact tendsto_const_nhds.inner (𝕜:=ℂ) (field_limit ha y)

theorem field_comm (ha : Summable (fun k => ‖a k‖^2)) (hb : Summable (fun k => ‖b k‖^2))
    {d : ℂ} (hd : HasSum (skew a b) d) :
    field a ha * field b hb - field b hb * field a ha = d • (1:Op) := by
  apply LinearMap.ext
  intro y
  refine val_ext fun μ => ?_
  rw [← basis_left,← basis_left]
  let x := ket μ
  change ⟪j x,j ((field a ha * field b hb - field b hb * field a ha) y)⟫_ℂ =
    ⟪j x,j ((d • (1:Op)) y)⟫_ℂ
  rw [LinearMap.sub_apply,Module.End.mul_apply,Module.End.mul_apply,map_sub,inner_sub_right,
    ← field_sym ha,← field_sym hb x (field a ha y),
    LinearMap.smul_apply,Module.End.one_apply,map_smul,inner_smul_right]
  refine tendsto_nhds_unique (((field_limit ha x).inner (𝕜:=ℂ) (field_limit hb y)).sub
    ((field_limit hb x).inner (𝕜:=ℂ) (field_limit ha y))) ?_
  have hd' : Tendsto (fun s : Finset Momentum => ∑ k ∈ s, skew a b k) atTop (𝓝 d) := hd
  refine (hd'.mul_const ⟪j x,j y⟫_ℂ).congr' (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [sym,sym s b x (trunc s a y),← inner_sub_right,← map_sub,← Module.End.mul_apply,
    ← Module.End.mul_apply,← LinearMap.sub_apply,finite_comm,LinearMap.smul_apply,
    Module.End.one_apply,map_smul,inner_smul_right]

#print axioms field_sym
#print axioms field_norm
#print axioms field_comm
end Particles
end ADM.Slice.WaveSharp
