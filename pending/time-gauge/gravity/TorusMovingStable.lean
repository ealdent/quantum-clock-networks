import TorusMovingCoercive
import TorusMovingStrong

/-! # Uniform comparison data before and after moving the reference -/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter Set
open LatticeCharge (Site idx)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open TorusSpace Wheeler
open LatticeLift (kin)
open TorusAtlas (Atlas Gauge Ball Coord frame)
open TorusLapse (Cap)
open TorusStaticKin (lap hess correction reduce)
open Real (exp sqrt)
variable {s c a ε η δ C K : ℝ} {u : Atlas s c} {d z d' z' : Input}
  {X P B F : Tensor R} {f : R}

open Strong (strength_nn displacement_le h1_le)

theorem Control.enlarge (h : Control u d z K) (hK : K ≤ C) : Control u d z C where
  pos := h.pos
  shear := h.shear.trans (mul_le_mul_of_nonneg_right hK h.pos)
  first := h.first.trans (mul_le_mul_of_nonneg_right hK (Real.sqrt_nonneg _))
  weak F := (h.weak F).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hK (first_nn F)) (Real.sqrt_nonneg _))
  gauge y hy := by
    obtain ⟨f,hf,hw,hg⟩ := h.gauge y hy
    exact ⟨f,hf,hw,hg.trans (mul_le_mul_of_nonneg_right hK (by positivity))⟩

structure Stable (b : Gauge u) (d z : Input) (K : ℝ) : Prop extends Control u d z K where
  cap : ∀ x, Cap x ((g (u.core z)).q - delta) (1/256000)
  eq : energy u d z = corrected b d z
  strong : M (momentum u d z) ≤ K * strength d z
  div : W (divT chart (momentum u d z)) ≤ K * strength d z
  flat : M (free d z) ≤ K * (sqrt (energy u d z) + H2 (displacement d z))

variable {b : Gauge u}

theorem Stable.enlarge (h : Stable b d z K) (hK : K ≤ C) : Stable b d z C where
  toControl := h.toControl.enlarge hK
  cap := h.cap
  eq := h.eq
  strong := h.strong.trans (mul_le_mul_of_nonneg_right hK (strength_nn d z))
  div := h.div.trans (mul_le_mul_of_nonneg_right hK (strength_nn d z))
  flat := h.flat.trans (mul_le_mul_of_nonneg_right hK
    (add_nonneg (Real.sqrt_nonneg _) (H2_nonnegative _)))

theorem stable_near (b : Gauge u) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ p in 𝓝 (diagonal s), p.1.1 = p.2.1 → Stable b p.1 p.2 K := by
  obtain ⟨A,hA,hc⟩ := coercive b
  obtain ⟨B,_,hs⟩ := strong_bounds u
  obtain ⟨C,_,hf⟩ := strong_free u hA
  let K := max A (max B C)
  have ha : A ≤ K := le_max_left _ _
  have hb : B ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hh : C ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hA.trans ha,?_⟩
  filter_upwards [hc,hs,hf,(continuous_snd.tendsto (diagonal s)).eventually
    (metric_jets u one_pos)] with p hp hq hn hm hr
  obtain ⟨he,h⟩ := hp hr
  have hu := mul_le_mul_of_nonneg_right hb (strength_nn p.1 p.2)
  exact ⟨h.enlarge ha,hm.1,he,(hq hr).1.trans hu,(hq hr).2.trans hu,
    (hn hr h).trans (mul_le_mul_of_nonneg_right hh
      (add_nonneg (Real.sqrt_nonneg _) (H2_nonnegative _)))⟩

theorem Stable.choose (h : Stable b d z K) (hk : 1 ≤ K) (hy : 0 < η) :
    ∃ f : R, M (hess f) ≤ 36*K * (strength d z + η) ∧
      M (U u d z f) ≤ K * (sqrt (energy u d z) + η) ∧
      W (grad chart f) ≤ K * (sqrt (energy u d z) + η) := by
  obtain ⟨f,_,hf,hg⟩ := h.gauge η hy
  refine ⟨f,?_,(le_add_of_nonneg_right (W_nonneg _)).trans hg,
    (le_add_of_nonneg_left (M_nonneg _)).trans hg⟩
  have hq : ∀ x, Cap x (g (u.core z)).q 2 :=
    gauge_entry (m:=1/256000) (by norm_num) h.cap
  linarith only [hessian h.cap hf,gauge_pair_cap hq (momentum u d z),h.strong,
    mul_le_mul_of_nonneg_right hk hy.le,hy]

#print axioms Control.enlarge
#print axioms Stable.enlarge
#print axioms stable_near
#print axioms Stable.choose

end ADM.Quantum.Motion.Moving
