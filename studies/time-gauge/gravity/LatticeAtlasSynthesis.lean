import LatticeAtlasExpansion

/-! # A faithful synthesis map on the whole linear space of normalized coefficients -/
noncomputable section
namespace ADM.Quantum.LatticeAtlas
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 680000
open LatticeLift LatticeReduced
open LatticeCharge (Site Data charge synth idx)
open LatticeChart
open scoped ContDiff
open LatticeExact (sum_three sum_mean center)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open TensorForm (Index K vector amplitude)
open LatticeTT (pol)
variable {s c t : ℝ} {d : State}

theorem expansion_exists (x : Sequence) :
    ∃ A, Expansion (coefficient x) A ∧ Free A := by
  obtain ⟨F,he,hf⟩ := (beam_budget _ position_le).realize
  let b := ‖x‖ + 1
  let w : State := (0,angles b x,0)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨b • F w,expanding position_le he w ?_,(hf.tt w).scale b⟩
  intro i
  have lt : |x i| < b := (x.norm_coe_le_norm i).trans_lt (lt_add_one _)
  change b * (envelope i * Real.sin (Real.arcsin (x i/b))) = _
  rw [mul_left_comm,arc_right hb lt,coefficient]

theorem Expansion.add {x y : Sequence} {A B : Tensor R}
    (h : Expansion (coefficient x) A) (k : Expansion (coefficient y) B) :
    Expansion (coefficient (x+y)) (A+B) := by
  constructor
  · intro a b z
    simpa only [Pi.add_apply,coefficient,BoundedContinuousFunction.add_apply,mul_add,add_smul,
      map_add] using (h.point a b z).add (k.point a b z)
  · intro C
    simpa only [coefficient,BoundedContinuousFunction.add_apply,mul_add,add_mul,map_add]
      using (h.weak C).add (k.weak C)

theorem Expansion.scale {x : Sequence} {A : Tensor R}
    (h : Expansion (coefficient x) A) (r : ℝ) : Expansion (coefficient (r • x)) (r • A) := by
  have he (i : Index) : coefficient (r • x) i = r * coefficient x i := mul_left_comm _ _ _
  constructor
  · intro a b z
    simpa only [Pi.smul_apply,he,map_smul,smul_eq_mul,mul_assoc] using (h.point a b z).mul_left r
  · intro C
    simpa only [he,map_smul,smul_eq_mul,mul_assoc] using (h.weak C).mul_left r

def synthesize : Sequence →ₗ[ℝ] Tensor R where
  toFun x := (expansion_exists x).choose
  map_add' x y := (expansion_exists (x+y)).choose_spec.1.unique
    ((expansion_exists x).choose_spec.1.add (expansion_exists y).choose_spec.1)
  map_smul' r x := (expansion_exists (r • x)).choose_spec.1.unique
    ((expansion_exists x).choose_spec.1.scale r)

theorem synthesis (x : Sequence) : Expansion (coefficient x) (synthesize x) :=
  (expansion_exists x).choose_spec.1

theorem synthesis_free (x : Sequence) : Free (synthesize x) :=
  (expansion_exists x).choose_spec.2

theorem synthesize_injective : Function.Injective synthesize := by
  intro x y he
  ext i
  apply mul_left_cancel₀ (envelope_pos i).ne'
  change coefficient x i = coefficient y i
  rw [← (synthesis x).read i,← (synthesis y).read i,he]

variable (u : Atlas s c)

theorem Atlas.X_eq (h : Ball s u.t d) : u.X d = synthesize d.2.1 :=
  (u.expansionX h).unique (synthesis _)

theorem Atlas.K_eq (h : Ball s u.t d) : u.K d = synthesize d.2.2 :=
  (u.expansionK h).unique (synthesis _)

#print axioms synthesis
#print axioms synthesize_injective
end ADM.Quantum.LatticeAtlas
