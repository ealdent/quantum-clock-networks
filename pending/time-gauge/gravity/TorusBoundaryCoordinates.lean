import TorusBoundaryUniform
import TorusClipInner
import TorusSaturationBase

/-! # Independent variation of three real normalized coordinates -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Boundary
open TorusSpace Wheeler Filter Set
open LatticeCharge (Site idx)
open AntiWick.Infinite.Signal (third third_cont inject inject_derivative inject_origin third_of_force)
open TensorForm (Index)
open LatticeAtlas (Sequence envelope loss lighter site)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {d : State} {u : Atlas s c}
variable {S : Finset Site}

open AntiWick.Infinite.Signal (band)
open LatticeAtlas (envelope_pos)

def axis : Plane := fun b => if b = 1 then 1 else 0

def flat (ha : 0 < a) (U : Site → ℝ) : Coord :=
  bound ha (fun _ => a/2,fun i => (a/2 * U i) • axis)

def boxed (U : Site → ℝ) := ∀ i, band (U i)

theorem boxed_update {U : Site → ℝ} (h : boxed U) (i : Site) {x : ℝ} (hx : band x) :
    boxed (Function.update U i x) := by
  intro j
  by_cases e : j = i
  · subst j; simpa using hx
  · simpa [e] using h j

theorem at_flat (ha : 0 < a) {U : Site → ℝ} (h : boxed U) (i : Site) (b : Fin 2) :
    (flat ha U).2 (idx i b) = (a/2 * U i) * axis b := by
  have ht : sqLength ((a/2 * U i) • axis) ≤ a^2/4 := by
    have he : (U i)^2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    simp [sqLength,axis]
    nlinarith [mul_le_mul_of_nonneg_left he (sq_nonneg a)]
  exact identity_on ha ht _

theorem at_delta (i j : Site) (b : Fin 2) :
    (delta i).2 (idx j b) = if j = i then axis b else 0 := by
  have e : idx j b = idx i 1 ↔ j = i ∧ b = 1 :=
    ⟨fun h => ⟨congrArg site h,congrArg (fun l : Index => l.2.2) h⟩,
      by rintro ⟨rfl,rfl⟩; rfl⟩
  simp only [delta,wave,Prod.smul_snd,BoundedContinuousFunction.smul_apply,
    smul_eq_mul,tone_apply,e,axis]
  split_ifs <;> simp_all [(envelope_pos (idx i 1)).ne']

theorem change_flat (ha : 0 < a) {U : Site → ℝ} (h : boxed U)
    (i : Site) {x : ℝ} (hx : band x) :
    flat ha (Function.update U i x) =
    flat ha (Function.update U i 0) + x • ((a/2) • delta i) := by
  have hz := boxed_update h i (show band (0:ℝ) by simp [band])
  have he := boxed_update h i hx
  apply slots_injective
  refine Prod.ext ?_ (funext fun j => funext fun b => ?_)
  · simp only [slots,flat,delta,wave,Prod.fst_add,Prod.smul_fst,smul_zero,add_zero]; rfl
  · simp only [slots,Prod.snd_add,Prod.smul_snd,BoundedContinuousFunction.add_apply,
      BoundedContinuousFunction.smul_apply,smul_eq_mul,at_flat ha he,at_flat ha hz,at_delta]
    by_cases e : j = i
    · subst j; simp; ring
    · simp [e]

#print axioms at_flat
#print axioms at_delta
#print axioms change_flat

end ADM.Quantum.TorusAtlas.Clip.Boundary
