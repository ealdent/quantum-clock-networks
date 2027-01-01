import TorusQuadraticBridgeCut

/-! A pointwise two-state inequality. Only a first moment is needed for
the state X transported by the full dynamics. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic
open Filter Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site coefficient)
open TorusAtlas (Atlas Coord weaken weakCoord cutoff)
open TorusAtlas.Clip (Window domain domain_iff)
open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral analyze law)
open AntiWick.Infinite.Packet (Labels)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000
variable {a s c t L : ℝ} {u : Atlas s c}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {w : Window u a} {S : Finset Site} {l : ℝ}

variable {p E X Y W J : ℝ}

private theorem scaled_young (hp : 0 ≤ p) (he : 0 ≤ E) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    p^17 * (E ^ ((9:ℝ)/8) + p^2 * E + p^19) * X * Y ≤
      p^18 * E * X^2 + (p^2 * E)^2 * Y^2 + p^36 * (X^2 + Y^2) := by
  let b := E ^ ((1:ℝ)/8)
  have hb : 0 ≤ b := Real.rpow_nonneg he _
  have he8 : b^8 = E := by
    unfold b
    rw [← Real.rpow_mul_natCast he]
    norm_num
  have he9 : b^9 = E ^ ((9:ℝ)/8) := by
    unfold b
    rw [← Real.rpow_mul_natCast he]
    norm_num
  have h0 := mul_nonneg he (sq_nonneg (p^9*X-p^10*Y))
  have h1 := mul_nonneg (sq_nonneg Y) (sq_nonneg (p^2*E-p^18))
  have h2 := mul_nonneg (pow_nonneg hp 36) (sq_nonneg (X-Y))
  have h3 := mul_nonneg (sq_nonneg (p^2*E)) (sq_nonneg Y)
  have h4 := mul_nonneg (pow_nonneg hp 36) (sq_nonneg Y)
  have h5 := mul_nonneg (pow_nonneg hp 36) (sq_nonneg X)
  rcases le_total b (p^2) with ho | ho
  · have hf : E ^ ((9:ℝ)/8) ≤ p^2*E := by
      rw [← he9,← he8,pow_succ b 8,mul_comm]
      exact mul_le_mul_of_nonneg_right ho (pow_nonneg hb 8)
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (pow_nonneg hp 17)) hx) hy
    linarith only [hh,h0,h1,h2,h3,h5]
  · have hs : 2 * p^17 * E ^ ((9:ℝ)/8) * X * Y ≤
        p^18 * E * X^2 + (p^2 * E)^2 * Y^2 := by
      rw [← he9,← he8]
      have hr := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sq_nonneg p) ho 3) (show 0 ≤ 2*p^11*b^9*X*Y by positivity)
      linarith only [hr,sq_nonneg (p^9*b^4*X-p^2*b^8*Y)]
    linarith only [hs,h0,h1,h2,h3,h4,h5]

theorem young (hp : 0 ≤ p) (hu : p ≤ 1) (he : 0 ≤ E) (hj : 0 ≤ J)
    (hec : p^2 * E ≤ W + J*p^19) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    p^17 * (E ^ ((9:ℝ)/8) + p^2 * E + p^19) * X * Y ≤
      p^18 * E * X^2 + 2 * (W * W * Y^2) + p^36 * (X^2 + (1+2*J^2) * Y^2) := by
  have hs := mul_le_mul_of_nonneg_left (show p^19 ≤ p^18 by rw [pow_succ]; exact mul_le_of_le_one_right (pow_nonneg hp _) hu) hj
  have hb := mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg (sq_nonneg _) he) (hec.trans (add_le_add_left hs W)) 2) (sq_nonneg Y)
  refine (scaled_young hp he hx hy).trans ?_
  linarith only [hb,mul_nonneg (sq_nonneg (W-J*p^18)) (sq_nonneg Y)]

open Noise (meter)
theorem point_comparison (w : Window u a) :
    ∃ C > (0:ℝ), ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (L p t : ℝ),
      0 ≤ p → p ≤ 1 → exp (-L) ≤ p^19 → |t| ≤ a → ∀ z : Labels,
      let E := (meter β ρ w t).value z
      let W := (cost β ρ w (modes L) (p^2) t).value z
      ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y →
        p^17 * |(clockK β ρ w t).value z - (driver β ρ w (modes L) (p^2) t).value z| * X * Y ≤
          C * (p^18 * E * X^2 + 2 * (W * W * Y^2) +
            p^36 * (X^2 + (1+2*(tailBound s a)^2) * Y^2)) := by
  obtain ⟨C,hC,h⟩ := symbol_bound w
  refine ⟨C,hC,?_⟩
  intro β ρ L p t hp hu ht hr z
  dsimp only
  intro X Y hx hy
  have h2 : p^2 ≤ 1 := pow_le_one₀ hp hu
  have hg := (h β ρ L (p^2) t (sq_nonneg _) h2 hr z).trans
    (mul_le_mul_of_nonneg_left (add_le_add_left ht _) hC.le)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hg (pow_nonneg hp 17)) hx) hy).trans ?_
  rw [mul_left_comm, mul_assoc C,mul_assoc C,Noise.meter_value,Noise.energy,cost_value]
  apply mul_le_mul_of_nonneg_left _ hC.le
  exact young hp hu (vacuumEnergy_pos _) (tailBound_nonneg s a)
    ((cut_bounds L (Noise.point_mem β ρ w hr z) (sq_nonneg _) h2).2.1.trans
      (add_le_add_left (mul_le_mul_of_nonneg_left ht (tailBound_nonneg s a)) _)) hx hy

#print axioms young
#print axioms point_comparison
end ADM.Quantum.Osgood.Quadratic
