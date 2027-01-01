import GowdyVolumeUVCommutant

/-! # No nonconstant persistent bounded position observable in the balanced sector -/
noncomputable section
namespace ADM.Gowdy.VolumeUV.Rigidity
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Product (Op)
open Weyl (phase phase_add phase_norm phase_zero phase_cont)
open scoped InnerProductSpace ComplexConjugate
variable {w a b t k : ℝ} {n : ℕ}


open VolumeUVDirect (constLift constLift_ae)
open History (Kin)
open MeasureTheory Set
open Product (site)
variable {U : ℝ → ℝ → Op State} {S : Set ℝ} {T : State →L[ℂ] State}

theorem field_comm (i j : ℕ) (g r : ℝ) (x : State) :
    field i g (field j r x) = field j r (field i g x) := by
  apply VolumeUVDirect.constLift_commute
  intro y
  by_cases hij : i = j
  · subst j
    change ((site ground i (push r)).trans (site ground i (push g))) y =
      ((site ground i (push g)).trans (site ground i (push r))) y
    rw [← Product.site_trans,← Product.site_trans,push_trans,push_trans,add_comm]
  exact Product.site_commute ground hij _ _ _

theorem probe_apply (U : ℝ → ℝ → Op State) (a b : ℝ) (n : ℕ) (g : ℝ) (x : State) :
    probe U a b n g x = U b a (field n g (U a b x)) := by
  rw [probe,transported,LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,
    field,VolumeUVDirect.constLift_eq_lift]

/-- Bicommutant of the bounded position-pair tests at a single slice. -/
def FieldOnly (T : State →L[ℂ] State) : Prop :=
  ∀ B : State →L[ℂ] State, (∀ n g x, B (field n g x) = field n g (B x)) →
    ∀ x, T (B x) = B (T x)

theorem FieldOnly.now (h : FieldOnly T) (n : ℕ) (g : ℝ) (x : State) :
    T (field n g x) = field n g (T x) :=
  h (field n g).toLinearIsometry.toContinuousLinearMap (fun j r => field_comm n j g r) x

theorem FieldOnly.weyl (h : FieldOnly T) (p q : ℝ) (x : State) :
    T (ArealFree.W p q x) = ArealFree.W p q (T x) :=
  h (ArealFree.W p q).toLinearIsometry.toContinuousLinearMap
    (fun n g y => (VolumeUVDirect.constLift_W (site ground n (push g)) p q y).symm) x

theorem FieldOnly.scalar (h : FieldOnly T) (hu : Propagates U) (hs : a ∈ closure (S \ {a}))
    (hl : ∀ b ∈ S, ∀ n g x, T (probe U a b n g x) = probe U a b n g (T x)) :
    ∃ c : ℂ, ∀ x, T x = c • x :=
  VolumeUVDirect.tensor_weyl_scalar Ω vacuum_unit tests tests_scalar T
    (Sees.tests_comm ⟨h.now,hl⟩ hu hs) h.weyl

/-- A bounded observable that stays a function of positions along the history is constant. -/
theorem field_only_constant (hu : Propagates U) (hs : a ∈ closure (S \ {a}))
    (F : ℝ → State →L[ℂ] State) (ha : FieldOnly (F a)) (hf : ∀ b ∈ S, FieldOnly (F b))
    (hv : ∀ b ∈ S, ∀ x, F b (U a b x) = U a b (F a x)) :
    ∃ c : ℂ, ∀ b ∈ insert a S, ∀ x, F b x = c • x := by
  have he (b : ℝ) (hb : b ∈ S) (y : State) : F a (U b a y) = U b a (F b y) := by
    apply (U a b).injective
    rw [← hv b hb,hu.compose,hu.compose,hu.self,hu.self]
  obtain ⟨c,hc⟩ := ha.scalar hu hs (fun b hb n g x => by
    rw [probe_apply,probe_apply,he b hb,(hf b hb).now,hv b hb])
  refine ⟨c,fun b hb => ?_⟩
  rcases hb with rfl | hb
  · exact hc
  intro x
  obtain ⟨y,rfl⟩ := (U a b).surjective x
  rw [hv b hb,hc,map_smul]

#print axioms field_comm
#print axioms probe_apply
#print axioms FieldOnly.now
#print axioms FieldOnly.weyl
#print axioms FieldOnly.scalar
#print axioms field_only_constant

end ADM.Gowdy.VolumeUV.Rigidity
