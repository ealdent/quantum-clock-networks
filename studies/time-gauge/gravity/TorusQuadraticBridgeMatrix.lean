import TorusQuadraticBridgeYoung
import TorusQuadraticBridgeMoment

/-! Integrate the two-state estimate against the exact occupied-spectator
Gaussian frame. -/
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

open AntiWick.Infinite (diagonal diagonal_integrable operator_inner resolution_sq)
open Noise (meter)

theorem matrix_bound {F G M W : Probe AllMode} {p C J : ℝ} (hp : 0 ≤ p)
    (hb : ∀ z : Labels, ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y →
      p^17 * |F.value z - G.value z| * X * Y ≤
        C * (p^18 * M.value z * X^2 + 2 * (W.value z * W.value z * Y^2) +
          p^36 * (X^2 + J * Y^2))) (x y : Fock AllMode) :
    p^17 * ‖⟪x,(F.op - G.op) y⟫_ℂ‖ ≤
      C * (p^18 * expect M.op x + 2 * square W y + p^36 * (‖x‖^2 + J * ‖y‖^2)) := by
  have hx := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (analyze AllMode x))).mp (Lp.memLp _)
  have hy := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (analyze AllMode y))).mp (Lp.memLp _)
  let D := W.product W
  have he := diagonal_integrable M.value M.measurable M.bounded x
  have hw := diagonal_integrable D.value D.measurable D.bounded y
  have hxy := hx.add'' (hy.const_mul J)
  have hql := (he.const_mul (p^18)).add'' (hw.const_mul 2)
  have hu := (hql.add'' (hxy.const_mul (p^36))).const_mul C
  rw [← Noise.sub_op (A:=F) (B:=G) (D:=Noise.minus F G) (fun _ => rfl),Probe.op,
    operator_inner,← Real.norm_of_nonneg (pow_nonneg hp 17),← norm_smul,← integral_smul]
  refine (norm_integral_le_of_norm_le hu ?_).trans_eq ?_
  · filter_upwards with z
    simp only [norm_smul,Real.norm_of_nonneg (pow_nonneg hp 17),
      norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
    change p^17 * (‖analyze AllMode x z‖ * |F.value z - G.value z| * ‖analyze AllMode y z‖) ≤
      C * (p^18 * (M.value z * ‖analyze AllMode x z‖^2) +
        2 * (W.value z * W.value z * ‖analyze AllMode y z‖^2) +
        p^36 * (‖analyze AllMode x z‖^2 + J * ‖analyze AllMode y z‖^2))
    rw [← mul_assoc (p^18),← mul_assoc (p^17),mul_comm ‖analyze AllMode x z‖,← mul_assoc]
    exact hb z _ _ (norm_nonneg _) (norm_nonneg _)
  · change _ = C * (p^18 * expect M.op x + 2 * expect D.op y + _)
    rw [integral_const_mul,integral_add hql (hxy.const_mul (p^36)),
      integral_add (he.const_mul _) (hw.const_mul _),integral_const_mul,
      integral_const_mul,integral_const_mul,integral_add hx (hy.const_mul J),
      integral_const_mul,resolution_sq,resolution_sq]
    simp only [expect,Probe.op,AntiWick.Infinite.diagonal,Complex.ofReal_re]

theorem matrix_comparison (w : Window u a) :
    ∃ C > (0:ℝ), ∀ (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (L p t : ℝ),
      0 ≤ p → p ≤ 1 → exp (-L) ≤ p^19 → |t| ≤ a → ∀ x y : Fock AllMode,
        p^17 * ‖⟪x,((clockK β ρ w t).op - (driver β ρ w (modes L) (p^2) t).op) y⟫_ℂ‖ ≤
        C * (p^18 * expect (meter β ρ w t).op x +
          2 * square (cost β ρ w (modes L) (p^2) t) y +
          p^36 * (‖x‖^2 + (1+2*(tailBound s a)^2) * ‖y‖^2)) := by
  obtain ⟨C,hC,h⟩ := point_comparison w
  exact ⟨C,hC,fun β ρ L p t hp hu hb ht =>
    matrix_bound hp (h β ρ L p t hp hu hb ht)⟩

#print axioms matrix_bound
#print axioms matrix_comparison
end ADM.Quantum.Osgood.Quadratic
