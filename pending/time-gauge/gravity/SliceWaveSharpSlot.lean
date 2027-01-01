import SliceWaveSharpSharp
import SliceLocalFormTimes

/-! # A bounded form comparison retaining the entire neutral sector -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

namespace Bounded
open Particles (Occ H E j space time evolution rot project fixed ground vacuum)
open scoped InnerProduct
open ContinuousLinearMap

abbrev inc := Particles.J

def entry (k : Momentum) (v : H) (μ : Occ) : ℂ :=
  if k ∈ μ then v (μ.erase k) else 0

theorem entry_norm (k : Momentum) (v : H) :
    HasSum (fun μ => ‖entry k v μ‖^2) (‖v‖^2) := by
  refine ((Particles.inj k).hasSum_iff ?_).mp ?_
  · intro μ hμ
    have hm : k ∉ μ := fun h => hμ ⟨_,Multiset.cons_erase h⟩
    simp [entry,hm]
  refine (Particles.mass_sum v).congr_fun fun μ => ?_
  simp [entry]

/-- A normalized one-quantum shift without the bosonic square root. -/
def insertMode (k : Momentum) : H →ₗᵢ[ℂ] H where
  toFun v := ⟨entry k v,memℓp_gen (by simpa using (entry_norm k v).summable)⟩
  map_add' v w := lp.ext (funext fun μ => show entry k (v+w) μ =
    entry k v μ + entry k w μ by simp only [entry]; split <;> simp)
  map_smul' c v := lp.ext (funext fun μ => show entry k (c • v) μ =
    c * entry k v μ by simp [entry])
  norm_map' v := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    ((Particles.mass_sum _).unique (entry_norm k v))

def site (k : Momentum) : E →ₗᵢ[ℂ] H := (insertMode k).comp inc

theorem entry_site (k : Momentum) (v : E) (μ : Occ) :
    site k v μ = if k ∈ μ then inc v (μ.erase k) else 0 := rfl

theorem site_support (k : Momentum) (v : E) (μ : Occ) (h : μ.sum ≠ k) :
    site k v μ = 0 := by
  rw [entry_site]
  split
  · rename_i hμ
    apply v.property
    intro he
    have hc := congrArg Multiset.sum (Multiset.cons_erase hμ)
    rw [Multiset.sum_cons,he,add_zero] at hc
    exact h hc.symm
  rfl

theorem orthogonal {k l : Momentum} (h : k ≠ l) (v w : E) : ⟪site k v,site l w⟫_ℂ = 0 := by
  refine (lp.hasSum_inner (𝕜:=ℂ) (site k v) (site l w)).unique
    (hasSum_zero.congr_fun fun μ => ?_)
  by_cases hm : μ.sum = k
  · rw [site_support l w μ (hm.trans_ne h),inner_zero_right]
  rw [site_support k v μ hm,inner_zero_left]

theorem site_neutral (v : E) : site 0 v ∈ Particles.neutral := site_support 0 v

theorem site_killed {k : Momentum} (h : k ≠ 0) (v : E) : project (site k v) = 0 :=
  Particles.project_orthogonal _ fun μ hm => site_support _ _ μ (hm.trans_ne h.symm)

theorem rotate_site {φ : Occ → ℝ} {ω : Momentum → ℝ} (hd : ∀ k μ, φ (k ::ₘ μ) = ω k + φ μ)
    (k : Momentum) (v : H) :
    rot φ (insertMode k v) = phase (ω k) • insertMode k (rot φ v) := by
  apply lp.ext
  funext μ
  rw [Particles.rot_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  change phase (φ μ) * entry k v μ = phase (ω k) * entry k (rot φ v) μ
  simp only [entry]
  split
  · rename_i hm
    have he := hd k (μ.erase k)
    rw [Multiset.cons_erase hm] at he
    rw [he,phase_add,Particles.rot_apply,mul_assoc]
  simp

theorem site_space (d : X) (k : Momentum) (v : E) :
    space d (site k v) = phase (angle k d) • site k v := by
  have h := rotate_site (φ:=Particles.spacePhase d) (ω:=fun k => angle k d)
    (by intros; rw [Particles.spacePhase,Multiset.sum_cons,angle_plus]; rfl) k (inc v)
  exact h.trans (congrArg (fun x => phase (angle k d) • insertMode k x) (fixed.stable d v))

def reducedTime (r : ℝ) : E →ₗᵢ[ℂ] E where
  toFun v := ⟨time r (inc v),(Particles.neutral_iff _).mpr fun d => by
    rw [← Particles.time_space,fixed.stable]⟩
  map_add' v w := Subtype.ext (show time r (inc (v+w)) = time r (inc v) + time r (inc w) by
    rw [map_add,map_add])
  map_smul' c v := Subtype.ext (show time r (inc (c • v)) = c • time r (inc v) by
    rw [map_smul,map_smul])
  norm_map' v := show ‖time r (inc v)‖ = ‖v‖ by rw [LinearIsometry.norm_map,LinearIsometry.norm_map]

theorem time_reduced (r : ℝ) (v : E) : time r (inc v) = inc (reducedTime r v) := rfl

theorem site_time (r : ℝ) (k : Momentum) (v : E) :
    time (-r) (site k v) = phase (freq k*r) • site k (reducedTime (-r) v) :=
  rotate_site (φ:=Particles.timePhase (-r)) (ω:=fun k => freq k*r)
    (by intros; rw [Particles.timePhase,Particles.total_cons,Particles.timePhase]; ring) k (inc v)

#print axioms orthogonal
#print axioms site_time
#print axioms site_space
end Bounded
end ADM.Slice.WaveSharp
