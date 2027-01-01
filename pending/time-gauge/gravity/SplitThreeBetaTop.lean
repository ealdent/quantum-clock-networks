import SplitThreeBetaLocal

/-! # Highest trace coefficient of the genuine field-dependent shift -/
noncomputable section
namespace ADM.Split.Three
open SplitLimit SplitWick TorusSpace Finset Filter SplitADM Repeat
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1050000
set_option maxRecDepth 3000

namespace BetaTest
variable {n : ℕ} {x : Cell n}


def movedSite (s : Cell n) := s + rot n (eight.steps n)

def gradC (n : ℕ) (k : I) := sample n (chart.d k c)

def principal (u : Raw n) (s : Cell n) : ℝ :=
  ∑ i, ∑ j, momentumAt u s i j * ∑ k,
    (delta k j * gridDiff n i r1 (gradC n k) s + delta i k * gridDiff n j r1 (gradC n k) s)

theorem grad_step (i k : I) :
    gridDiff n i r1 (gradC n k) =
      if i = 0 ∧ k = 0 then (-(Real.sin (mesh n) / mesh n)) • sample n c else 0 := by
  by_cases hk : k = 0
  · subst k
    have he : gradC n 0 = -sample n (sn 0) := by
      funext s
      simp [gradC,sample,c,d_cs]
    rw [he,map_neg,diff_sin]
    by_cases hi : i = 0 <;> simp [hi]
  · have he : gradC n k = 0 := by
      funext s
      simp [gradC,sample,c,d_cs,hk]
    simp [he,hk]

theorem principal_eq (u : Raw n) (s : Cell n) :
    principal u s = (-2 * (Real.sin (mesh n) / mesh n)) * sample n c s *
      u (s,(0,0),true) := by
  simp [principal,delta,grad_step,Fin.sum_univ_three,momentumAt]
  ring

theorem read_moved (u : Raw n) (s : Cell n) (i j : I) :
    read u s (moved i j) = read u (movedSite s) (q i j) := by
  change read u s (.coeff (half R)) * _ = read u (movedSite s) (.coeff (half R)) * _
  rw [read_half,read_half]
  rfl

theorem read_movedD (u : Raw n) (s : Cell n) (k i j : I) :
    read u s (movedD k i j) = read u (movedSite s) (dq r1 k i j) := by
  change read u s (.coeff (half R)) * _ = read u (movedSite s) (.coeff (half R)) * _
  rw [read_half,read_half]
  rfl

theorem weight (i : I) : 1 * chart.d i c - c * chart.d i 1 = chart.d i c := by simp

variable (u : Raw n) (s : Cell n)

theorem beta_top (k : I) : Top u s (betaE 1 c k) 14 (gradC n k s) := by
  have hb (l : I) : Top u s (.coeff (1 * chart.d l c - c * chart.d l 1)) 0
      (gradC n l s) := by
    rw [weight]
    exact Lead.const _
  have hd := (top_delta u s).mul (top_delta u s)
  have h := (hd.mul hd).mul (Top.total (fun l => (trace_cof u s k l).mul (hb l)))
  simpa [betaE,delta,weight] using h

theorem beta_diff_top (i k : I) :
    Top u s (.step (.diff i r1) (betaE 1 c k)) 14 (gridDiff n i r1 (gradC n k) s) := by
  unfold Repeat.Top
  simp only [read_diff]
  exact Lead.scale _ (Lead.sub (beta_top u (s+rot n (arm i r1 n)) k)
    (beta_top u (s+rot n (-arm i r1 n)) k))

theorem shift_top : Top u s (betaShift 1 c) 15 (principal u s) := by
  have hm (i j : I) : Top u s (moved i j) 1 (delta i j) := by
    simp only [Repeat.Top,read_moved]
    exact top_q u _ i j
  have hd (k i j : I) : Top u s (movedD k i j) 1 0 := by
    simp only [Repeat.Top,read_movedD]
    exact top_dq u _ _ _ _ _
  have h := Top.total fun i => Top.total fun j => (top_p u s i j).mul
    (Top.total fun k => (((beta_top u s k).mul (hd k i j)).add
      ((hm k j).mul (beta_diff_top u s i k))).add ((hm i k).mul (beta_diff_top u s j k)))
  simpa only [betaShift,pairE,principal,mul_zero,zero_add] using h

#print axioms movedSite
#print axioms gradC
#print axioms principal
#print axioms grad_step
#print axioms principal_eq
#print axioms read_moved
#print axioms read_movedD
#print axioms weight
#print axioms beta_top
#print axioms beta_diff_top
#print axioms shift_top
end BetaTest
end ADM.Split.Three
