import TorusMixRays

/-! # Exact third-ray response of a two-cosine momentum datum -/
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
open ScaleTT (waveTrace waveTrace_cosine cosine_reflect)
open EinsteinVertex (mean_closed mean_three resonance)

def cosineTensor (p : Ray) (A : Tensor ℝ) := tensor p.val A (Real.pi / 2)

theorem together_comm (p q : Ray) : together p q = together q p := Subtype.ext (add_comm _ _)

theorem cross_trace (p q : Ray) (C A B : Tensor ℝ) :
    waveTrace (cosineTensor (together p q) C) (cosineTensor p A) (cosineTensor q B) =
      pair C (act A B) / 4 := by
  have h : -(together p q).val + p.val + q.val = 0 := by
    change -(p.val + q.val) + p.val + q.val = 0
    abel
  unfold cosineTensor
  rw [← cosine_reflect (together p q).val C, waveTrace_cosine,
    mean_closed h (neg_ne_zero.mpr (forward_ne (together p q).property))
      (forward_ne p.property) (forward_ne q.property),
    add_zero,add_zero,Real.sin_pi_div_two]
  ring

theorem self_trace {k p : Ray} (h : k.val ≠ p.val + p.val) (C A : Tensor ℝ) :
    waveTrace (cosineTensor k C) (cosineTensor p A) (cosineTensor p A) = 0 := by
  have h₁ := forward_ne (forward_sum (forward_sum k.property p.property) p.property)
  have h₂ : k.val + p.val - p.val ≠ 0 := by rw [add_sub_cancel_right]; exact forward_ne k.property
  have h₃ : k.val - p.val + p.val ≠ 0 := by rw [sub_add_cancel]; exact forward_ne k.property
  have h₄ : k.val - p.val - p.val ≠ 0 := by rw [sub_sub]; exact sub_ne_zero.mpr h
  simp only [cosineTensor,waveTrace_cosine,mean_three,resonance,if_neg h₁,if_neg h₂,
    if_neg h₃,if_neg h₄,add_zero,zero_div,mul_zero]

/-- Both self-pairs drop out. Two mixed entries of weight 1/4 and the factor 2
of the kinetic term leave the unweighted matrix contraction. -/
theorem channel {A B C : Tensor ℝ} (h : p ≠ q)
    (ha : TT p.val A) (hb : TT q.val B) (hc : TT (together p q).val C) :
    avg (bending (cosineTensor (together p q) C) (cosineTensor p A + cosineTensor q B)) =
      pair C (act A B) := by
  have hp : (together p q).val ≠ p.val + p.val := fun e =>
    h (Subtype.ext (add_left_cancel e).symm)
  have hq : (together p q).val ≠ q.val + q.val := fun e =>
    h (Subtype.ext (add_right_cancel e))
  have htr : pair delta (cosineTensor p A + cosineTensor q B) = 0 := by
    rw [pair_add,cosineTensor,cosineTensor,LatticeTT.tensor_trace ha,LatticeTT.tensor_trace hb,add_zero]
  have hx : waveTrace (cosineTensor (together p q) C) (cosineTensor q B) (cosineTensor p A) =
      pair C (act A B) / 4 := by
    rw [together_comm,cross_trace,EinsteinVertex.Collinear.pair_swap hc.1 hb.1 ha.1]
  rw [bending,htr,zero_mul,sub_zero,two_mul,map_add]
  have e (U V W : Tensor R) : avg (pair U (act V W)) = waveTrace U V W := rfl
  simp only [add_act,act_add,pair_add,map_add,e,self_trace hp,self_trace hq,
    cross_trace,hx]
  ring

#print axioms channel
end ADM.Quantum.TorusModuli.Mix
