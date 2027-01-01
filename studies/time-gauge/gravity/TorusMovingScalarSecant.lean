import TorusMovingScalarSource
import TorusMovingScalarPair
import TorusMovingScalarJet

/-! # Four-point scalar comparison with shared metric displacement

The endpoint rates and momentum increments may change independently.
Only the displacement constraint is used in the estimate for the source.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set TorusSpace Wheeler Finset
open scoped Topology ContDiff
open TorusAtlas (Atlas Gauge Ball frame)
open TorusAtlas.Local (JointAt)
open TorusAtlas.Complementary (mid scalar_polar)
open TorusLapse (Cap)
open TorusStaticKin (reduce)
open LatticeChart (scalarEq)
open Real (exp)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1400000

variable {s c ε η δ C K A : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {Y : Vec R} {f : R}

namespace Scalar

theorem step (p : Duo × Duo) :
    ‖p.1-p.2‖ ≤ ‖p.1.1-p.2.1‖ + ‖p.1.2-p.2.2‖ := by
  rw [Prod.norm_def,Prod.fst_sub,Prod.snd_sub]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))

theorem source_diff (u : Atlas s c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (diagonal s,diagonal s),
      displacement p.1.1 p.1.2 = displacement p.2.1 p.2.2 →
      L (scalarD u p.1.1 p.1.2 - scalarD u p.2.1 p.2.2) ≤
        K*(‖p.1.1-p.2.1‖+‖p.1.2-p.2.2‖)*H2 (displacement p.2.1 p.2.2) := by
  obtain ⟨C,hC,hρ⟩ := rho_bounds u
  obtain ⟨S,hS,h₁,h₂⟩ := hρ 1 one_pos
  obtain ⟨A,ha,hA⟩ := alpha_bound s c
  obtain ⟨D,hd,hD⟩ := alpha_lip s c
  obtain ⟨E,he,hE⟩ := (lower_factored u).diff
  have ht : ∀ᶠ p in 𝓝 (diagonal s), p.1 ∈ S ∧ p.2 ∈ S :=
    (show ∀ᶠ d in 𝓝 (center s), d ∈ S from hS).prod_nhds
      (show ∀ᶠ d in 𝓝 (center s), d ∈ S from hS)
  let o := (diagonal s,diagonal s)
  have hp : Tendsto (fun p : Duo × Duo => (p.1.1,p.2.1)) (𝓝 o) (𝓝 (diagonal s)) :=
    (continuous_fst.comp continuous_fst).continuousAt.tendsto.prodMk_nhds
      (continuous_fst.comp continuous_snd).continuousAt.tendsto
  refine ⟨E+A*C+D*C,by positivity,?_⟩
  filter_upwards [ht.prod_nhds ht,hp.eventually hD,
    ((continuous_fst.comp continuous_fst).tendsto o).eventually hA,
    hE] with p hS' hα hv hl hx
  let t := ‖p.1.1-p.2.1‖+‖p.1.2-p.2.2‖
  let X := displacement p.2.1 p.2.2
  let ρ (q : Duo) := rho (u.core q.1) - rho (u.core q.2)
  have ht0 : 0 ≤ t := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hk := h₂ _ hS'.1.1 _ hS'.1.2 _ hS'.2.1 _ hS'.2.2 hx
  change L (ρ p.1 - ρ p.2) ≤ C*t*H2 (displacement p.1.1 p.1.2) at hk
  rw [hx] at hk
  have hi : L (ρ p.2) ≤ C*H2 X := (h₁ _ hS'.2.1 _ hS'.2.2).strong
  have hj : |alpha c p.1.1.1 - alpha c p.2.1.1| ≤ D*t :=
    hα.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hd.le)
  have hu : M X ≤ H2 X := (le_add_of_nonneg_right (G_nonneg _)).trans
    (le_add_of_nonneg_right (J_nonneg _))
  have hh := (hl hx).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (step p) he.le) hu (M_nonneg _) (mul_nonneg he.le ht0))
  have eq : scalarD u p.1.1 p.1.2 - scalarD u p.2.1 p.2.2 =
      (lower u p.1.1 p.1.2 - lower u p.2.1 p.2.2) -
      (alpha c p.1.1.1 • (ρ p.1 - ρ p.2) +
        (alpha c p.1.1.1 - alpha c p.2.1.1) • ρ p.2) := by
    simp only [source_eq,ρ,smul_sub,sub_smul]
    abel
  rw [eq]
  refine (gauge_L_sub _ _).trans ((add_le_add hh (L_add _ _)).trans ?_)
  rw [L_smul,L_smul]
  have h₃ := mul_le_mul hv hk (L_nonneg _) ha.le
  have h₄ := mul_le_mul hj hi (L_nonneg _) (mul_nonneg hd.le ht0)
  exact (add_le_add le_rfl (add_le_add h₃ h₄)).trans_eq
    (by change E*t*H2 X + (A*(C*t*H2 X)+D*t*(C*H2 X)) = _; unfold t X; ring)

end Scalar

theorem scalar_secant (u : Atlas s c) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ p in 𝓝 (diagonal s,diagonal s),
      ScalarSecant u p.1.1 p.1.2 p.2.1 p.2.2 K := by
  obtain ⟨A,hA,ha⟩ := scalarA_lip u
  obtain ⟨D,hD,hd⟩ := Scalar.source_diff u
  refine ⟨max A D,lt_max_of_lt_left hA,?_⟩
  filter_upwards [ha,hd] with p hp hq
  have hv := Scalar.step p
  have hm := mul_le_mul (le_max_left A D) hv (norm_nonneg _)
    (lt_max_of_lt_left hA).le
  refine ⟨fun x => (hp.1 x).le hm,fun x r => (hp.2 x r).le hm,fun hx => ?_⟩
  exact (hq hx).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) ((norm_nonneg _).trans hv)) (Rho.h2 _))

#print axioms Scalar.source_diff
#print axioms scalar_secant

end ADM.Quantum.Motion.Moving
