import SplitGaussianPulseTaylor
import SplitGaussianPulseTail

/-! # Passing to the limit in the scalar derivative recurrence -/
noncomputable section
namespace ADM.SplitWick.Recovery
open Grid Filter Topology Finset Set MeasureTheory
open scoped InnerProductSpace ComplexConjugate
set_option maxHeartbeats 950000
set_option maxRecDepth 2500
variable {β κ H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {J : Poly β κ → H} {A : ℕ → Op β κ} {V : ℝ} {s e τ : ℕ → ℝ} {t : ℝ}
  {U : ℕ → ℝ → Slice.Pair.Op H}

open ADM.Split.IID

/-- First fix the Taylor degree and pass to limiting moments. Only the resulting
scalar error estimate is sent to zero as the degree grows. -/
theorem scalar_gaussian {f : ℕ → ℕ → ℝ → ℂ} {b : ℂ} {P : ℝ} (hP : 0 ≤ P)
    (hτ : Tendsto τ atTop (𝓝 t))
    (hd : ∀ j k r, HasDerivAt (f j k) (-Complex.I * (τ j:ℂ) * f j (k+1) r) r)
    (hi : ∀ k, Tendsto (fun j => f j k 0) atTop (𝓝 (gaussian (V:ℂ) k * b)))
    {B : ℕ → ℕ → ℝ} (hb : ∀ j k r, ‖f j k r‖ ≤ B j k)
    (hm : ∀ k, Tendsto (fun j => B j k) atTop
      (𝓝 (Real.sqrt ‖gaussian (V:ℂ) (2*k)‖ * P))) :
    Tendsto (fun j => f j 0 1) atTop (𝓝 ((Real.exp (-V*t^2/2):ℂ) * b)) := by
  let c := fun r : ℝ => -Complex.I * (r:ℂ)
  let g := fun n : ℕ => ∑ k ∈ range (2*n+1), (c t)^k / (k.factorial:ℂ) *
    (gaussian (V:ℂ) k * b)
  let a := fun (n j : ℕ) => ∑ k ∈ range (2*n+1), (c (τ j))^k /
    (k.factorial:ℂ) * f j k 0
  let R := fun k : ℕ => ‖c t‖^k / (k.factorial:ℝ) *
    (Real.sqrt ‖gaussian (V:ℂ) (2*k)‖ * P)
  let L := (Real.exp (-V*t^2/2):ℂ) * b
  have hc : Tendsto (fun j => c (τ j)) atTop (𝓝 (c t)) :=
    ((Complex.continuous_ofReal.tendsto _).comp hτ).const_mul _
  have ht : Tendsto (fun n => 2*n+1 : ℕ → ℕ) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n+1 by omega) tendsto_id
  have hlim : Tendsto (fun n => R (2*n+1) + dist (g n) L) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n => R (2*n+1)) atTop (𝓝 0) :=
      (tail_limit (c t) (V:ℂ) hP).comp ht
    have h₂ : Tendsto g atTop (𝓝 L) := tendsto_gaussian V t b
    simpa only [dist_self,add_zero] using h₁.add (h₂.dist (tendsto_const_nhds (x:=L)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (hlim.eventually_lt_const hε).exists
  have h₁ : Tendsto (a n) atTop (𝓝 (g n)) := by
    unfold a g
    exact tendsto_finset_sum _ fun k _ => ((hc.pow k).div_const _).mul (hi k)
  have h₂ : Tendsto (fun j => ‖c (τ j)‖^(2*n+1) / ((2*n+1).factorial:ℝ) * B j (2*n+1))
      atTop (𝓝 (R (2*n+1))) :=
    ((hc.norm.pow _).div_const _).mul (hm _)
  filter_upwards [(h₂.add (h₁.dist (tendsto_const_nhds (x:=L)))).eventually_lt_const hn]
    with j hj
  refine (dist_triangle _ (a n j) L).trans_lt ((add_le_add_right ?_ _).trans_lt hj)
  rw [dist_eq_norm]
  exact scalar_remainder (hd j) (2*n) (hb j _)

theorem GaussianMoments.moving_power (h : GaussianMoments A V)
    (hJ : Realizes J) (ha : Energy.Symmetric A) (k : ℕ) (u : Poly β κ)
    {y : ℕ → H} {v : H} (hy : Tendsto y atTop (𝓝 v)) :
    Tendsto (fun j => ⟪J (((A j)^k) u),y j⟫_ℂ) atTop
      (𝓝 (gaussian (V:ℂ) k * ⟪J u,v⟫_ℂ)) := by
  let z := conj (gaussian (V:ℂ) k) • J u
  have he (x : H) : ⟪z,x⟫_ℂ = gaussian (V:ℂ) k * ⟪J u,x⟫_ℂ := by
    rw [show z = _ from rfl,inner_smul_left,starRingEnd_self_apply]
  rw [←he]
  refine moving hJ.dense (h.power_norm hJ ha k u).isBoundedUnder_le.eventually_le ?_ hy
  intro w
  rw [he,hJ.inner]
  exact (h k u w).congr' (Eventually.of_forall fun j => by
    dsimp only
    rw [hJ.inner,symmetric_power ha k j])

#print axioms scalar_gaussian
#print axioms GaussianMoments.moving_power
end ADM.SplitWick.Recovery
