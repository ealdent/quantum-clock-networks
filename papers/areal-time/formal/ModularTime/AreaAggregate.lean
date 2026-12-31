import ModularTime.AreaTriangular
import ModularTime.AreaUpper

/-! Turn two commuting dilation bits into estimates of the two coordinates
of the triangular chart. Only the two marginal mean squares are used. -/
noncomputable section
namespace ModularTime.Gowdy.Dilation
open Real Set Filter Finset Design
open scoped Topology
set_option maxHeartbeats 1000000

def firstCoin (u z : ℝ) := 1/2+u^2/2*(z-1/2)
def secondCoin (y z : ℝ) := (1-y+2*z)/3

theorem coins {u y z : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hz : z ∈ Icc (0:ℝ) 1) :
    firstCoin u z ∈ Icc (0:ℝ) 1 ∧ secondCoin y z ∈ Icc (0:ℝ) 1 := by
  have h := pow_le_one₀ hu.1 hu.2 (n:=2)
  unfold firstCoin secondCoin
  exact ⟨⟨by nlinarith [hz.1], by nlinarith [hz.2]⟩,
    ⟨by linarith [hy.2,hz.1],by linarith [hy.1,hz.2]⟩⟩

theorem coin_means (κ v A : ℝ) {u : ℝ} (hu : 0 < u) :
    let y := curve κ v A u
    let z := curve κ v A (u/2)
    firstCoin u z = 1/2+3/50*u^3*(reading κ (u,v,A)).1 ∧
    secondCoin y z = 1/2+3/50*u^3*(reading κ (u,v,A)).2 := by
  intro y z
  rw [reading_at _ _ _ hu]
  unfold firstCoin secondCoin y z
  dsimp only
  constructor <;> field_simp <;> ring

variable {ι Ω H : Type*} [Fintype ι] [Fintype Ω] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {m B : ℕ} {E δ C : ℝ} {c d b : ι → ℝ}

def convexWeights (δ : ℝ) (c d n : ι → ℝ) (i : ι) :=
  δ * weight d (excess δ c 0) n i * c i

theorem aggregate (hm : 0 < (m:ℝ)) (hB : 0 < (B:ℝ)) (hc : ∀ i, 0 ≤ c i)
    (hb : ∀ i, 0 < b i) (hd : ∀ i, 0 ≤ d i) (hE : ∀ i, b i*d i = E)
    (hr : root m ((m:ℝ)*B) c 0 d δ) (hC : 0 < C) :
    ∃ n ∈ feasible m ((m:ℝ)*B), ∃ S : Panel m ι → Schedule m B ι → ℝ,
    (∀ i, 0 ≤ convexWeights δ c d n i) ∧ (∑ i, convexWeights δ c d n i) = 1 ∧
    (∀ σ : Schedule m B ι, 0 ≤ prob n σ) ∧ (∑ σ : Schedule m B ι, prob n σ = 1) ∧
    ∀ f : ι → ℝ, ∀ O : Observation m ι Ω H b (fun i => 1/2+C*c i*f i) E,
    (∑ j : Ω × Schedule m B ι, O.p j.1*prob n j.2*
      (S (O.y j.1) j.2 - ∑ i, convexWeights δ c d n i * f i)^2) ≤ 3*(δ/C)^2 := by
  obtain ⟨hδ,n,hn,_,hv⟩ := hr
  let u := excess δ c 0
  let v := residual d u n
  let w := weight d u n
  let S := fun (y : Panel m ι) (s : Schedule m B ι) =>
    δ/C * (score v y s - ∑ i, w i*(1/2))
  have hu (i : ι) : 0 ≤ u i := le_max_right _ _
  have hw (i : ι) : 0 ≤ w i := by
    have hi : 0 ≤ n i := hn.1.1 i
    exact mul_nonneg hi (div_nonneg (hu i) (add_nonneg zero_le_one (mul_nonneg (hd i) hi)))
  refine ⟨n,hn,S,fun i => mul_nonneg (mul_nonneg hδ.le (hw i)) (hc i),?_,
    prob_nonneg hm hB hn,prob_one m B n,?_⟩
  · have he := separation d n c 0 δ
    rw [hv] at he
    simp only [Pi.zero_apply,mul_zero,sum_const_zero,add_zero] at he
    unfold convexWeights
    simpa only [mul_sum,← mul_assoc] using he
  intro f O
  let g := fun i => 1/2+C*c i*f i
  let μ := ∑ i, w i*g i
  have ht := full_panel_bound O.A O.ψ O.unit hm hn hb hE hd hu O.budget
  have hs := sampled hm hB hn v O.y O.bits μ O.p O.nonneg O.mass
  have he : (∑ i, convexWeights δ c d n i * f i) =
      δ/C*(μ - ∑ i, w i*(1/2)) := by
    unfold μ g
    rw [← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    change δ*w i*c i*f i = _
    field_simp
    ring
  have hz : (∑ j : Ω × Schedule m B ι, O.p j.1*prob n j.2*
      (score v (O.y j.1) j.2-μ)^2) ≤ 3 := by
    change _ ≤ (∑ ω, O.p ω*(full w (O.y ω) - ∑ i, w i*g i)^2) + ∑ i, n i*(v i)^2 at hs
    rw [O.born w] at hs
    exact hs.trans (ht.trans_eq (by change 3*value d (excess δ c 0) n = _;rw [hv,mul_one]))
  rw [he]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hz (sq_nonneg (δ/C)))
  rw [sum_mul]
  apply sum_congr rfl
  intro j _
  unfold S
  ring

end ModularTime.Gowdy.Dilation
