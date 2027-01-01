import TorusMovingStrongSecant
import TorusMovingScalarSecant
import TorusMovingDiv

/-! # Strong momentum estimates near the diagonal

The two comparisons can have different scales. Within a comparison the
endpoints must agree in scale. Only the estimate from the relative energy
uses the control hypothesis.
-/
noncomputable section
namespace ADM.Quantum.Motion.Moving
open Filter TorusSpace Wheeler
open scoped Topology ContDiff
open TorusAtlas (Atlas Ball)
open TorusLapse (Cap)
open Real (exp sqrt)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c C K : ℝ} {u : Atlas s c} {d z d' z' : Input}

theorem Strong.near (u : Atlas s c) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ p in 𝓝 (diagonal s),
      Ball s u.t p.1 ∧ Ball s u.t p.2 ∧
      (∀ x, Cap x ((g (u.core p.2)).q - delta) (1/256000)) ∧
      (∀ x, Cap x (scalarA u p.1 p.2) (1/144)) ∧
      L (scalarD u p.1 p.2) ≤ D * H2 (displacement p.1 p.2) := by
  obtain ⟨D,hD,h⟩ := scalarD_near u
  refine ⟨D,hD,?_⟩
  have hq := q_small u (by norm_num : (0:ℝ) < 1/256000)
  filter_upwards [u.near.prod_nhds (u.near.and hq),
    scalarA_small u (by norm_num : (0:ℝ) < 1/144),h 1 one_pos] with p hp ha hd
  exact ⟨hp.1,hp.2.1,hp.2.2,ha.1,hd.1⟩

/-- The two free increments bound both the momentum and its flat divergence.
No energy estimate or constraint on the translation charge is needed. -/
theorem strong_bounds (u : Atlas s c) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ p in 𝓝 (diagonal s), p.1.1 = p.2.1 →
      M (momentum u p.1 p.2) ≤ K * strength p.1 p.2 ∧
      W (divT chart (momentum u p.1 p.2)) ≤ K * strength p.1 p.2 := by
  obtain ⟨D,hD,h⟩ := Strong.near u
  obtain ⟨E,hE,hσ,_⟩ := Strong.scales s
  refine ⟨6 * (D + 1 + E),by linarith only [hD,hE],?_⟩
  filter_upwards [h,(continuous_snd.tendsto (diagonal s)).eventually hσ,
    div_strong u (by norm_num : (0:ℝ) < 1/8)] with p hp he hw hr
  obtain ⟨hd,hz,hq,ha,ht⟩ := hp
  have hb := Strong.point hd hz hr hD he.1 hq ha ht hw
  exact ⟨(le_add_of_nonneg_right (W_nonneg _)).trans hb,
    (le_add_of_nonneg_left (M_nonneg _)).trans hb⟩

/-- At fixed control constant, the free momentum is bounded by the
square root of relative energy and two derivatives of the displacement. -/
theorem strong_free (u : Atlas s c) (hC : 1 ≤ C) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ p in 𝓝 (diagonal s), p.1.1 = p.2.1 →
      Control u p.1 p.2 C →
      M (free p.1 p.2) ≤ K * (sqrt (energy u p.1 p.2) + H2 (displacement p.1 p.2)) := by
  obtain ⟨D,hD,h⟩ := Strong.near u
  obtain ⟨E,hE,hσ,_⟩ := Strong.scales s
  refine ⟨E * (50*C + 3*D),one_le_mul_of_one_le_of_one_le hE (by linarith only [hD,hC]),?_⟩
  filter_upwards [h,(continuous_snd.tendsto (diagonal s)).eventually hσ]
    with p hp he hr hc
  obtain ⟨hd,hz,hq,ha,ht⟩ := hp
  exact Strong.free_point hd hz hr hD hC he.2 hq ha ht hc

/-- With the free increments held fixed, moving both endpoints costs their
total displacement times the original strength. The two pairs need not lie
on the same scale slice as each other. -/
theorem strong_secant (u : Atlas s c) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ p in 𝓝 (diagonal s,diagonal s),
      let d := p.1.1
      let z := p.1.2
      let d' := p.2.1
      let z' := p.2.2
      d.1 = z.1 → d'.1 = z'.1 →
      displacement d z = displacement d' z' → free d z = free d' z' →
      M (momentum u d' z' - momentum u d z) +
        W (divT chart (momentum u d' z' - momentum u d z)) ≤
        K * (‖d'-d‖ + ‖z'-z‖) * strength d z := by
  obtain ⟨K,hK,hb⟩ := strong_bounds u
  obtain ⟨_,_,h⟩ := Strong.near u
  obtain ⟨E,hE,_,hσ⟩ := Strong.scales s
  obtain ⟨Q₀,hQ,hl⟩ := q_lip u
  obtain ⟨S,hS,hs⟩ := scalar_secant u
  obtain ⟨C,hC,hw⟩ := div_secant u
  have hz : Tendsto (fun p : Duo × Duo => (p.2.2,p.1.2))
      (𝓝 (diagonal s,diagonal s)) (𝓝 (center s,center s)) :=
    (continuous_snd.snd.prodMk continuous_fst.snd).tendsto _
  have hswap : Tendsto (fun p : Duo × Duo => (p.2,p.1))
      (𝓝 (diagonal s,diagonal s)) (𝓝 (diagonal s,diagonal s)) :=
    (continuous_snd.prodMk continuous_fst).tendsto _
  refine ⟨6 * (S + 9*(S+Q₀)*K + C*(1+K) + E),?_,?_⟩
  · have hK₀ := zero_lt_one.trans_le hK
    have hn : 0 ≤ S + 9*(S+Q₀)*K + C*(1+K) := by positivity
    linarith only [hE,hn]
  filter_upwards [(h.and hb).prod_nhds h,hz.eventually (hσ.and hl),
    hswap.eventually hs,hw (1/8) (by norm_num)] with p hp he ht hv
  dsimp only
  intro hr hr' hX hV
  obtain ⟨⟨⟨hd,hz₀,_⟩,hb₀⟩,hd',hz',hq',ha',_⟩ := hp
  exact Strong.difference hd hz₀ hr hd' hz' hr' hX hV hS hQ hC hE he.1 hq' ha' he.2 ht
    (hb₀ hr).1 (hv hX.symm)

#print axioms Strong.near
#print axioms strong_bounds
#print axioms strong_free
#print axioms strong_secant

end ADM.Quantum.Motion.Moving
