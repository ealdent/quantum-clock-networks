import TorusChargeCostTail

/-! # Rigidity of the escaping null stress at the frequency threshold -/
noncomputable section
namespace ADM.Quantum.AntiWick.Infinite.Packet.Cost
open Filter MeasureTheory Set
open scoped Topology Real BigOperators ComplexConjugate InnerProductSpace ENNReal
open LatticeCharge (Site)
open TorusQuantum (Mode Occ)
open TorusSpace
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1150000

open Charge
variable {α β : Labels} {ψ : ℝ → ↥neutral}


theorem proj_limit (hp : Localized α ψ) (ha : HasFirst α) :
    Tendsto (fun x => proj (direction (flow α)) (flux x)) (escaping ψ)
      (𝓝 (-size (flow α))) := by
  have ht := scalar_limit (x:=flux) (v:=-flow α) (direction (flow α)) (flux_limit hp ha)
  rwa [proj_neg,direction_eq] at ht

theorem linear_limit (hp : Localized α ψ) (ha : HasFirst α) (i j : I) :
    Tendsto (fun x => linear (direction (flow α)) (flux x) i j) (escaping ψ)
      (𝓝 (tensor (flow α) i j)) := by
  rw [← linear_at]
  simp only [linear]
  refine ((((scalar_limit (x:=flux) (v:=-flow α) _ (flux_limit hp ha)).mul_const _).mul_const _).sub
    ((flux_limit hp ha j).const_mul _)).sub ((flux_limit hp ha i).const_mul _)

/-- A universal near-threshold estimate. The comparison uses the actual
energy outside the retained sites. No energy cap or bound on its mean is assumed. -/
theorem excess (hp : Localized α ψ) (ha : HasFirst α) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in escaping ψ, ∀ i j : I,
      |stress x i j - tensor (flow α) i j| ≤ 2 * (energy x - size (flow α)) + ε := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  let R := size (flow α)
  let T := tensor (flow α) i j
  let d := direction (flow α)
  have hd : Tendsto (fun x => 2 * (proj d (flux x) + R) +
      |linear d (flux x) i j - T|) (escaping ψ) (𝓝 0) := by
    simpa only [R,T,d,neg_add_cancel,sub_self,abs_zero,mul_zero,add_zero] using
      (((proj_limit hp ha).add_const R).const_mul 2).add
        (((linear_limit hp ha i j).sub_const T).abs)
  filter_upwards [hd.eventually (gt_mem_nhds hε),
    (law_limit ψ).eventually (positive ψ)] with x hx hh
  have he : 2 * (proj d (flux x) + R) + |linear d (flux x) i j - T| < ε := hx
  refine (abs_sub_le _ (linear d (flux x) i j) _).trans ?_
  change _ + |linear d (flux x) i j - T| ≤ 2 * (energy x - R) + ε
  linarith only [he,stress_bound x hh.le (show size d ≤ 1 from direction_le _) i j]

theorem gap_limit (hp : Localized α ψ) (ha : HasFirst α) {E : ℝ}
    (hc : Tendsto (budget freq) (occupationLaw ψ) (𝓝 E)) :
    Tendsto (tail (tilt (direction (flow α)))) (escaping ψ) (𝓝 (E - minimum α)) := by
  have ht := (energy_limit hp ha hc).add (proj_limit hp ha)
  rw [show E - first α + -size (flow α) = E - minimum α by unfold minimum; ring] at ht
  exact ht.congr fun x => (gap_eq x _).symm

theorem energy_optimal (hp : Localized α ψ) (ha : HasFirst α)
    (hc : Tendsto (budget freq) (occupationLaw ψ) (𝓝 (minimum α))) :
    Tendsto energy (escaping ψ) (𝓝 (size (flow α))) := by
  simpa only [minimum,add_sub_cancel_left] using energy_limit hp ha hc

theorem stress_optimal (hp : Localized α ψ) (ha : HasFirst α)
    (hc : Tendsto (budget freq) (occupationLaw ψ) (𝓝 (minimum α))) (i j : I) :
    Tendsto (fun x => stress x i j) (escaping ψ) (𝓝 (tensor (flow α) i j)) := by
  let d := direction (flow α)
  have ht : Tendsto (fun x => stress x i j - linear d (flux x) i j)
      (escaping ψ) (𝓝 0) := by
    apply squeeze_zero_norm' _ (show Tendsto (fun x => 2 * tail (tilt d) x) (escaping ψ) (𝓝 0)
      from by simpa only [sub_self,mul_zero] using (gap_limit hp ha hc).const_mul 2)
    filter_upwards [(law_limit ψ).eventually (positive ψ)] with x hx
    rw [Real.norm_eq_abs, gap_eq]
    exact stress_bound x hx.le (direction_le _) i j
  simpa only [d,sub_add_cancel,zero_add] using ht.add (linear_limit hp ha i j)

#print axioms excess
#print axioms gap_limit
#print axioms stress_optimal

end ADM.Quantum.AntiWick.Infinite.Packet.Cost
