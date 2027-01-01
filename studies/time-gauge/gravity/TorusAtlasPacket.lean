import TorusAtlasCoordinates

/-! # The joint angular shape, with no cutoff in the TT support -/
noncomputable section
namespace ADM.Quantum.TorusAtlas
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
variable {s c t : ℝ} {d : State}

open LatticeAtlas (beam beam_budget budget reserve FamilyBudget Expansion)

def shear (l : State →L[ℝ] Coord) : Mat State := fun d =>
  uniform (fun i => Real.sin ((l d).1 i))

theorem shear_profile (l : State →L[ℝ] Coord) : Profile (shear l) := by
  apply Profile.of_shape
  refine ⟨fun _ => (TorusModuli.uniform_probe _).tt,fun i j => ?_⟩
  simp only [shear,TorusModuli.uniform_sum,Finset.sum_apply,Pi.smul_apply]
  apply Modes.fin
  intro k
  exact .wave ((ContinuousLinearMap.proj k : Hom →L[ℝ] ℝ).comp (hIn.comp l))
    ((TorusModuli.uniform_probe _).tt.trig i j)

def channel (l : State →L[ℝ] Coord) (i : Index) : State →L[ℝ] ℝ :=
  (BoundedContinuousFunction.evalCLM ℝ i).comp (fIn.comp l)

theorem channel_le {l : State →L[ℝ] Coord} (hl : ‖l‖ ≤ 1) (i : Index) : ‖channel l i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  exact ((l x).2.norm_coe_le_norm i).trans ((norm_snd_le _).trans
    ((l.le_opNorm _).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg x))))

def spread (L : Index → State →L[ℝ] ℝ) (i : Index) (s : State) := loss i • beam L i s


theorem spread_budget (L : Index → State →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) :
    FamilyBudget (spread L) (fun i => |loss i| * budget i) := by
  have h := beam_budget _ hL
  refine ⟨reserve,fun i y => (h.tt i y).scale _,fun i a b => (h.cost i a b).scale _,?_,?_⟩
  · intro i j a b
    simp only [spread,Pi.smul_apply,Derivation.map_smul]
    exact (h.first i j a b).scale _
  · intro i j k a b
    simp only [spread,Pi.smul_apply,Derivation.map_smul]
    exact (h.second i j k a b).scale _

theorem spread_eq {L : Index → State →L[ℝ] ℝ} {F : Mat State} (h : Represents (spread L) F)
    (w : State) {x : Sequence}
    (hx : ∀ i, t * (envelope i * Real.sin (L i w)) = coefficient (lighter x) i)
    {A : Tensor R} (he : Expansion (coefficient x) A) : t • F w = A := by
  funext a b
  apply eval_ext
  intro y
  have e := (h a b w y).mul_left t
  rw [Pi.smul_apply,Pi.smul_apply,map_smul,smul_eq_mul]
  apply e.unique
  refine (he.point a b y).congr_fun ?_
  intro i
  have eh : t * (loss i * (envelope i * Real.sin (L i w))) = coefficient x i := by
    rw [mul_left_comm,hx,coefficient,lighter_apply,mul_left_comm,mul_div_cancel₀ _ (loss_pos i).ne']
    rfl
  simp only [spread,beam,Pi.smul_apply,map_smul,smul_eq_mul,← mul_assoc,← eh]


def Joint (l : State →L[ℝ] Coord) (h : Mat State) : Prop :=
  ∃ F, Represents (spread (channel l)) F ∧ h = shear l + F

theorem joint_exists (l : State →L[ℝ] Coord) (hl : ‖l‖ ≤ 1) :
    ∃ h : Mat State, Joint l h ∧ Profile h := by
  obtain ⟨k,ek,hk⟩ := (spread_budget _ (channel_le hl)).realize
  exact ⟨_,⟨k,ek,rfl⟩,(shear_profile l).add hk⟩

#print axioms joint_exists
#print axioms spread_eq
end ADM.Quantum.TorusAtlas
