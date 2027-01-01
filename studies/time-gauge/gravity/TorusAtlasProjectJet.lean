import TorusAtlasProjectRealize

/-! # Absolute spatial derivative bounds and termwise differentiation -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Project
open TorusSpace Wheeler Filter
open LatticeLift LatticeReduced
open LatticeCharge (Site Data idx)
open LatticeChart (Mat Cost Mcost Modes Shape base affine amount prepare
  linked system Complement Regular scalarEq vectorEq)
open LatticeAtlas (Free Profile Patch Represents Sequence coefficient envelope loss
  loss_one loss_pos lighter lighter_apply lighter_norm angles)
open TorusModuli (Hom uniform)
open TensorForm (Index)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2800
set_option maxHeartbeats 820000
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (Lattice TT freqSq freq tensor pol)
open LatticeAtlas (atomTT atom_pack atom_free SmoothLimit)
open Contact (partials)

open TensorForm (K K_pos)
open LatticeAtlas (pol_bound component_bound)
open LatticeTT (d_sine phase_quarter)
variable {x : Data}

theorem jet_shape (x : Data) (a b : I) (i : Index) (js : List I) :
    ∃ (q r : ℝ), partials js (piece x i a b) = q • sine i.1.val r ∧
      |q| ≤ 2 * (K i ^ js.length * |x i|) := by
  induction js with
  | nil =>
    refine ⟨x i * pol i.1.val i.2.1 a b,TensorForm.shift i.2.2,?_,?_⟩
    · rw [← smul_smul]
      rfl
    rw [abs_mul,List.length_nil,pow_zero,one_mul,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_left (pol_bound i a b) (abs_nonneg _)
  | cons j js ih =>
    obtain ⟨q,r,hq,hb⟩ := ih
    refine ⟨q * (i.1.val j:ℝ),r + Real.pi/2,?_,?_⟩
    · change chart.d j (partials js (piece x i a b)) = _
      rw [hq,Derivation.map_smul,d_sine,phase_quarter,smul_smul]
    rw [abs_mul,List.length_cons,pow_succ]
    refine (mul_le_mul hb (component_bound i j) (abs_nonneg _) ((abs_nonneg _).trans hb)).trans_eq ?_
    ring

def bound (x : Data) (js : List I) (i : Index) := 2 * (K i ^ js.length * |x i|)

theorem jet_bound (x : Data) (a b : I) (js : List I) (i : Index) (y : Point) :
    |eval y (partials js (piece x i a b))| ≤ bound x js i := by
  obtain ⟨q,r,e,h⟩ := jet_shape x a b i js
  rw [e,map_smul,smul_eq_mul,sine_eval,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans h

theorem bound_sum (hx : Rapid x) (js : List I) : Summable (bound x js) :=
  (hx js.length).mul_left _

theorem jet_sum (hx : Rapid x) (a b : I) (js : List I) (y : Point) :
    HasSum (fun i => eval y (partials js (piece x i a b))) (eval y (partials js (total hx a b))) := by
  induction js generalizing y with
  | nil =>
    change HasSum (fun i => eval y (piece x i a b)) (eval y (total hx a b))
    rw [← eval_total]
    exact ((bound_sum hx []).of_norm_bounded (fun i => jet_bound x a b [] i y)).hasSum
  | cons j js ih =>
    let v := fun i => partials js (piece x i a b)
    let w := partials js (total hx a b)
    have bd (i : Index) (z : Point) : ‖eval z (chart.d j (v i))‖ ≤ bound x (j::js) i :=
      jet_bound x a b (j::js) i z
    have d := hasDerivAt_tsum (bound_sum hx (j::js))
      (fun i => hasDerivAt_axis j (v i) y)
      (fun i r => bd i (y+r • axis j)) (y₀:=0) (ih _).summable 0
    have e (r : ℝ) : (∑' i, eval (y+r • axis j) (v i)) = eval (y+r • axis j) w :=
      (ih _).tsum_eq
    simp_rw [e] at d
    have eq := d.unique (hasDerivAt_axis j w y 0)
    simp only [zero_smul,add_zero] at eq
    change HasSum (fun i => eval y (chart.d j (v i))) (eval y (chart.d j w))
    rw [← eq]
    exact ((bound_sum hx (j::js)).of_norm_bounded (fun i => bd i y)).hasSum

theorem value_sum (hx : Rapid x) (a b : I) (y : Point) :
    HasSum (fun i => eval y (piece x i a b)) (eval y (total hx a b)) := jet_sum hx a b [] y

#print axioms jet_bound
#print axioms jet_sum
end ADM.Quantum.TorusAtlas.Project
