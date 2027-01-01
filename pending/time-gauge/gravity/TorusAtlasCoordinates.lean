import LatticeAtlasConvergence
import TorusModuli

/-! # Joint Banach coordinates for five uniform shears and all nonzero wave modes -/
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

abbrev Coord := Hom × Sequence
abbrev State := ℝ × Coord × Coord

def height : State →L[ℝ] ℝ := ContinuousLinearMap.fst _ _ _
def xIn : State →L[ℝ] Coord :=
  (ContinuousLinearMap.fst _ _ _).comp (ContinuousLinearMap.snd _ _ _)
def pIn : State →L[ℝ] Coord :=
  (ContinuousLinearMap.snd _ _ _).comp (ContinuousLinearMap.snd _ _ _)
def hIn : Coord →L[ℝ] Hom := ContinuousLinearMap.fst _ _ _
def fIn : Coord →L[ℝ] Sequence := ContinuousLinearMap.snd _ _ _

theorem xIn_le : ‖xIn‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun d => by
    rw [one_mul]
    exact (norm_fst_le _).trans (norm_snd_le _)
theorem pIn_le : ‖pIn‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun d => by
    rw [one_mul]
    exact (norm_snd_le _).trans (norm_snd_le _)

def both (L : Sequence →L[ℝ] Sequence) : State →L[ℝ] State :=
  let g := hIn.prod (L.comp fIn)
  height.prod ((g.comp xIn).prod (g.comp pIn))

theorem both_apply (L : Sequence →L[ℝ] Sequence) (d : State) :
    both L d = (d.1,(d.2.1.1,L d.2.1.2),(d.2.2.1,L d.2.2.2)) := rfl

def relax : Sequence →L[ℝ] Sequence :=
  LinearMap.mkContinuous
    { toFun := lighter
      map_add' := by
        intro x y
        ext i
        simp only [lighter_apply,BoundedContinuousFunction.add_apply,add_div]
      map_smul' := by
        intro r x
        ext i
        change (r * x i) / loss i = r * (x i / loss i)
        rw [mul_div_assoc] }
    1 (fun x => by rw [one_mul]; exact lighter_norm x)

/-- The internal chart has four spare powers of spatial decay. -/
def weaken : State →L[ℝ] State := both relax

def keep (S : Finset Site) : Sequence →L[ℝ] Sequence :=
  LinearMap.mkContinuous
    { toFun := LatticeAtlas.trim S
      map_add' := by
        intro x y
        ext i
        simp only [LatticeAtlas.trim_apply,BoundedContinuousFunction.add_apply]
        split <;> simp
      map_smul' := by
        intro r x
        ext i
        change LatticeAtlas.trim S (r • x) i = r * LatticeAtlas.trim S x i
        rw [LatticeAtlas.trim_apply,LatticeAtlas.trim_apply]
        split
        · rfl
        · rw [mul_zero] }
    1 (fun x => by rw [one_mul]; exact LatticeAtlas.trim_norm S x)

def cutoff (S : Finset Site) : State →L[ℝ] State := both (keep S)

theorem keep_apply (S : Finset Site) (x : Sequence) (i : Index) :
    keep S x i = if LatticeAtlas.site i ∈ S then x i else 0 := LatticeAtlas.trim_apply _ _ _

theorem weaken_apply (d : State) :
    weaken d = (d.1,(d.2.1.1,lighter d.2.1.2),(d.2.2.1,lighter d.2.2.2)) := rfl

theorem cutoff_apply (S : Finset Site) (d : State) :
    cutoff S d = (d.1,(d.2.1.1,keep S d.2.1.2),(d.2.2.1,keep S d.2.2.2)) := rfl

#print axioms cutoff_apply
#print axioms weaken_apply
end ADM.Quantum.TorusAtlas
