import LatticeExactSystem

/-! # A quantitative estimate on the nonlinear residual

The small factor p is the cost of the prescribed amplitude. Spatial
frequencies remain unrestricted. -/
noncomputable section
namespace ADM.Quantum.LatticeExact
open TorusSpace Wheeler Filter
open LocalHessian (sine cosine phase sine_eval cosine_eval)
open LatticeTT (TT Lattice freqSq tensor mode)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 500000
open LatticeLift
open LatticeCharge (Site Data charge)

def incrementRate (H K M W p : ℝ) :=
  W * (122*(1+H)^2*(p*K+p*p*(2*M))*2 + p*p*(122*(1+H)^2*(2*M)))

def scalarRate (H K M W c p : ℝ) := p*(9*H) + |2/c| * incrementRate H K M W p
def shiftRate (H p : ℝ) := (1/2:ℝ) * (27*H*p)

theorem small_rates (H K M W c : ℝ) :
    ∀ᶠ p in 𝓝 (0:ℝ), p ≤ 1 ∧ scalarRate H K M W c p ≤ 1/800 ∧ shiftRate H p ≤ 1/800 := by
  have hs : ContinuousAt (scalarRate H K M W c) 0 := by
    unfold scalarRate incrementRate
    fun_prop
  have hd : ContinuousAt (shiftRate H) 0 := by
    unfold shiftRate
    fun_prop
  have hs' : scalarRate H K M W c 0 < 1/800 := by norm_num [scalarRate,incrementRate]
  have hd' : shiftRate H 0 < 1/800 := by norm_num [shiftRate]
  filter_upwards [gt_mem_nhds zero_lt_one,hs.eventually (gt_mem_nhds hs'),
    hd.eventually (gt_mem_nhds hd')] with p hp he hf
  exact ⟨hp.le,he.le,hf.le⟩

variable {h k : Tensor R} {δ p H K M W a c : ℝ} {X Y : Mat}

theorem increment_cost (hh : Control h H) (hk : Mcost (fun _ => k) K)
    (hw : Cost (fun s => inv h (amp δ s)) W) (hp : Cost (param δ) p) (hle : p ≤ 1)
    (he : ∀ s, (g (path h (amp δ s))).q = delta + amp δ s • h)
    (hx : Mcost X (2*M)) (ha : a ≤ 2*M) (hy : Mcost Y a) :
    Cost (fun s => increment h k (amp δ s) (X s) (Y s)) (incrementRate H K M W p * a) := by
  have hq := hh.metric hp hle he
  have hv := Mcost.moved hk hx hp
  have h₁ := (hq.kin hv hy).add (hq.kin hy hv)
  have h₂ := (amp_square hp).times (f := fun s => (amp δ s)^2) (hq.kin (hy.mono ha) hy)
  refine (hw.mul (h₁.add h₂)).mono (le_of_eq ?_)
  unfold incrementRate
  ring

theorem scalar_cost (F : ℝ → R) (hc : c ≠ 0) (hh : Control h H) (hk : Mcost (fun _ => k) K)
    (hw : Cost (fun s => inv h (amp δ s)) W) (hp : Cost (param δ) p) (hle : p ≤ 1)
    (he : ∀ s, (g (path h (amp δ s))).q = delta + amp δ s • h)
    (hx : Mcost X (2*M)) (ha : a ≤ 2*M) (hy : Mcost Y a) :
    Cost (system h k c F δ (X+Y) - system h k c F δ X - linear Y).1
      (scalarRate H K M W c p * a) := by
  have e : (system h k c F δ (X+Y) - system h k c F δ X - linear Y).1 =
      fun s => amp δ s • pair h (Y s) - (2/c:ℝ) • increment h k (amp δ s) (X s) (Y s) :=
    funext fun s => scalar_step h k hc F _ (he s) _ _
  rw [e]
  have h₁ := hp.times (f := amp δ) (hh.cost.pair hy)
  have h₂ := (increment_cost hh hk hw hp hle he hx ha hy).scale (2/c)
  refine (h₁.sub h₂).mono (le_of_eq ?_)
  unfold scalarRate
  ring

theorem shift_cost (F : ℝ → R) (c : ℝ) (X : Mat) (hh : Control h H)
    (hp : Cost (param δ) p) (hy : Mcost Y a) (j : I) :
    Weak ((system h k c F δ (X+Y) - system h k c F δ X - linear Y).2 j) (shiftRate H p * a) := by
  have e : (system h k c F δ (X+Y) - system h k c F δ X - linear Y).2 j =
      fun s => -((1/2:ℝ) • flux h (amp δ s • Y s) j) :=
    funext fun s => shift_step h k _ _ _ _
  rw [e]
  refine ((hh.flux (hy.times (f := amp δ) hp) j).scale (1/2)).neg.mono (le_of_eq ?_)
  rw [abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  unfold shiftRate
  ring

#print axioms increment_cost
#print axioms scalar_cost
#print axioms shift_cost
end ADM.Quantum.LatticeExact
