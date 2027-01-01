import TorusMixSeparation
import TorusMixRadial

/-! # Exact escape with shear retained, at every positive integer radial cutoff -/
noncomputable section
namespace ADM.Quantum.TorusModuli.Mix
open TorusSpace Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff NNReal
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 1100000

open ScaleTT (waveRay₁ waveRay₂ waveRay₃ waveSites waveSum rayCosine)
open EinsteinVertex (wave₁ wave₂ wave₃ k₁ k₂ k₃ A₁ A₂ A₃)
open LatticeTT (TT tensor freq)
open LatticeShear (bending)
open LatticeCharge (idx)
open LatticeLift
open Response (Evolution window)

open TensorForm (Ray forward_ne)
open EinsteinVertex.Collinear (direction forward_sum)
open LatticeTT (Lattice)

variable {S T : Finset Site} {p q : Ray} {s r c : ℝ}

theorem existence (hs : Saturated S) (hp : HasRay S p) (hq : HasRay S q)
    (hi : Independent p q) (r : ℝ) (hc : c ≠ 0) :
    ∃ (w : Ray) (hw : HasRay S w), Independent p w ∧ Skips S (together p w) ∧
      (enlarge S (together p w)).card = S.card + 2 ∧
      ∃ (u : Chart S r c) (v : Chart (enlarge S (together p w)) r c),
        Separates u v (subset_enlarge S (together p w)) hp hw r := by
  obtain ⟨w,hw,hi',hm,_,hk,hv⟩ := any_saturated hs hp hq hi
  obtain ⟨u⟩ := chart_exists S r hc
  obtain ⟨v⟩ := chart_exists (enlarge S (together p w)) r hc
  exact ⟨w,hw,hi',hm,hk,u,v,hv _ _ _ _⟩

open HJ.TensorCubic.Loop (sites mem_sites sites_mono)
open LatticeTT (freqSq freq_sq freq_pos)

variable {N M : ℕ}

@[local simp] private theorem entry_last {α : Type} (a : α) (b : Fin 2 → α) :
    Matrix.vecCons a b (2:I) = b 1 := rfl

def edge (N : ℕ) (hn : 0 < N) : Ray := ⟨![(N:ℤ),0,0],by left; simp [hn]⟩
def low : Ray := ⟨![0,1,0],by right; left; simp⟩

theorem edge_freq (hn : 0 < N) : freq (edge N hn).val = N := by
  have h : freqSq (edge N hn).val = (N:ℝ)^2 := by norm_num [freqSq,edge,Fin.sum_univ_three]
  rw [freq,h,Real.sqrt_sq (by positivity)]

theorem low_freq : freq low.val = 1 := by norm_num [freq,freqSq,low,Fin.sum_univ_three]

theorem edge_orthogonal (hn : 0 < N) : mixed (edge N hn) low = 0 := by
  norm_num [mixed,dot,direction,edge,low,Fin.sum_univ_three]

theorem edge_independent (hn : 0 < N) : Independent (edge N hn) low := by
  intro e
  have h := congrFun e 2
  simp [normal,wedge,direction,edge,low,hn.ne'] at h

theorem freq_size (k : Ray) : freq k.val ^ 2 = sizeSq k := by
  rw [freq_sq]
  simp only [freqSq,sizeSq,dot,direction,sq]

theorem edge_freq_sum (hn : 0 < N) :
    freq (together (edge N hn) low).val ^ 2 = (N:ℝ)^2 + 1 := by
  rw [freq_size,size_sum,← freq_size,← freq_size,edge_freq,low_freq,edge_orthogonal]
  ring

theorem edge_gap (hn : 0 < N) :
    (N:ℝ) < freq (together (edge N hn) low).val ∧
      freq (together (edge N hn) low).val < (N:ℝ)+1 := by
  let k := together (edge N hn) low
  have h : freq k.val ^ 2 = (N:ℝ)^2 + 1 := edge_freq_sum hn
  have hp := freq_pos (forward_ne k.property)
  change (N:ℝ) < freq k.val ∧ freq k.val < (N:ℝ)+1
  have hn' : (0:ℝ) < N := by exact_mod_cast hn
  constructor <;> nlinarith

theorem edge_member (hn : 0 < N) : HasRay (sites N) (edge N hn) := by
  intro i
  apply mem_sites.mpr
  exact (edge_freq hn).le

theorem low_member (hn : 0 < N) : HasRay (sites N) low := by
  intro i
  apply mem_sites.mpr
  change freq low.val ≤ (N:ℝ)
  rw [low_freq]
  exact_mod_cast hn

theorem edge_skips (hn : 0 < N) : Skips (sites N) (together (edge N hn) low) :=
  by
    intro i hi
    have he := mem_sites.mp hi
    change freq (together (edge N hn) low).val ≤ (N:ℝ) at he
    exact (edge_gap hn).1.not_ge he

theorem edge_large (hn : 0 < N) (hm : N < M) : HasRay (sites M) (together (edge N hn) low) := by
  intro i
  apply mem_sites.mpr
  apply (edge_gap hn).2.le.trans
  exact_mod_cast (show N+1 ≤ M from hm)

/-- The detector appears even upon passing to the very next integer
cutoff. One input has frequency N and the other frequency 1. -/
theorem radial_step (hn : 0 < N) (hm : N < M) (u : Chart (sites N) r c)
    (v : Chart (sites M) r c) :
    Separates u v (sites_mono hm.le) (edge_member hn) (low_member hn) r :=
  separates u v _ u.near.self_of_nhds v.near.self_of_nhds _ _ (edge_large hn hm)
    (edge_independent hn) (edge_skips hn)

/-- With normalized modes, the amplitude-squared coefficient in the
canonical force is independent of the cutoff. No uniform remainder
or uniform interval of existence in N is used here. -/
theorem radial_rate (hn : 0 < N) (hm : N < M) (v : Chart (sites M) r c) :
    Tendsto (fun a => momentum (outgoing (edge_large hn hm))
        (Response.flow v (includeData (sites_mono hm.le)
          (initial r (incoming (edge_member hn) (low_member hn)) a))) / a^2)
      (𝓝[≠] 0) (𝓝 (4/c * Real.exp (-(3*r)))) := by
  have h := channel_rate (sites_mono hm.le) (edge_member hn) (low_member hn)
    (edge_large hn hm) (edge_independent hn) v v.near.self_of_nhds
  rw [strength_perpendicular (edge_orthogonal hn),mul_one] at h
  exact h

#print axioms existence
#print axioms radial_step
#print axioms radial_rate
end ADM.Quantum.TorusModuli.Mix
