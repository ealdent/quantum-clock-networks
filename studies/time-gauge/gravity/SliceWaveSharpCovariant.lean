import SliceWaveSharpDiagonal

/-! # Exact spatial and time translation covariance on the common domain -/
noncomputable section
namespace ADM.Slice.WaveSharp
open MeasureTheory Filter Set
open scoped Real Topology ComplexConjugate InnerProductSpace
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2600
set_option maxHeartbeats 1000000

open Quantum.AntiWick (Fock basis basis_left)
namespace Particles

variable {φ : Occ → ℝ} {ω : Momentum → ℝ}

theorem raise_turn (hd : ∀ k μ, φ (k ::ₘ μ) = ω k + φ μ) (k : Momentum) (x : D) :
    rot φ (j (raise k x)) = phase (ω k) • j (raise k (turn φ x)) := by
  apply lp.ext
  funext μ
  rw [rot_apply,raise_apply,lp.coeFn_smul,Pi.smul_apply,raise_apply,turn_apply,rot_apply,
    smul_eq_mul]
  by_cases hm : k ∈ μ
  · have he := hd k (μ.erase k)
    rw [Multiset.cons_erase hm] at he
    rw [he,phase_add]
    ring
  rw [Multiset.count_eq_zero_of_notMem hm,amp_zero,zero_mul,zero_mul,mul_zero,mul_zero]

theorem lower_turn (hd : ∀ k μ, φ (k ::ₘ μ) = ω k + φ μ) (k : Momentum) (x : D) :
    rot φ (j (lower k x)) = conj (phase (ω k)) • j (lower k (turn φ x)) := by
  apply lp.ext
  funext μ
  rw [rot_apply,lower_apply,lp.coeFn_smul,Pi.smul_apply,lower_apply,turn_apply,rot_apply,
    smul_eq_mul,hd,phase_add]
  have hz : conj (phase (ω k)) * phase (ω k) = 1 := by
    rw [Complex.conj_mul',phase_norm]
    norm_num
  linear_combination (-amp (μ.count k + 1) * phase (φ μ) * j x (k ::ₘ μ)) * hz

theorem field_turn (hd : ∀ k μ, φ (k ::ₘ μ) = ω k + φ μ) {a b : Momentum → ℂ}
    (ha : Summable (fun k => ‖a k‖^2)) (hb : Summable (fun k => ‖b k‖^2))
    (h : ∀ k, b k = phase (ω k) * a k) (x : D) :
    rot φ (j (field a ha x)) = j (field b hb (turn φ x)) := by
  have ht : HasSum (fun k => term a k x) (j (field a ha x)) := (term_sum ha x).hasSum
  refine ((ht.mapL (rot φ).toContinuousLinearMap).congr_fun
    (g:=fun k => term b k (turn φ x)) ?_).unique (term_sum hb _).hasSum
  intro k
  change term b k (turn φ x) = rot φ (term a k x)
  rw [term,term,h,map_add,map_smul,map_smul,raise_turn hd,lower_turn hd,
    map_mul,smul_smul,smul_smul,mul_comm (a k),mul_comm (conj (a k))]

def spacePhase (d : X) (μ : Occ) := angle μ.sum d
def space (d : X) : H →ₗᵢ[ℂ] H := rot (spacePhase d)

theorem space_move (δ t : ℝ) (d x : X) (v : D) :
    space d (j (wave δ t x v)) = j (wave δ t (d+x) (turn (spacePhase d) v)) := by
  unfold wave
  split
  · exact field_turn (ω:=fun k => angle k d)
      (by intros; rw [spacePhase,Multiset.sum_cons,angle_plus]; rfl) _ _
      (amplitude_move δ t d x) v
  · simp

def total (μ : Occ) := (μ.map freq).sum

theorem total_cons (k : Momentum) (μ : Occ) : total (k ::ₘ μ) = freq k + total μ := by
  rw [total,Multiset.map_cons,Multiset.sum_cons,total]

theorem total_nonneg (μ : Occ) : 0 ≤ total μ := by
  apply Multiset.sum_nonneg
  intro i hi
  obtain ⟨k,_,rfl⟩ := Multiset.mem_map.mp hi
  exact (freq_pos k).le

def timePhase (s : ℝ) (μ : Occ) := -(total μ * s)
def time (s : ℝ) : H →ₗᵢ[ℂ] H := rot (timePhase s)

theorem time_move (δ r t : ℝ) (x : X) (v : D) :
    time (-r) (j (wave δ t x v)) = j (wave δ (r+t) x (turn (timePhase (-r)) v)) := by
  unfold wave
  split
  · exact field_turn (ω:=fun k => freq k*r)
      (by intros; rw [timePhase,total_cons,timePhase]; ring) _ _
      (amplitude_evolve δ r t x) v
  · simp

theorem time_space (s : ℝ) (d : X) (v : H) :
    time s (space d v) = space d (time s v) := by
  unfold time space
  rw [← rot_add,add_comm,rot_add]

#print axioms space_move
#print axioms time_move
#print axioms time_space
end Particles
end ADM.Slice.WaveSharp
