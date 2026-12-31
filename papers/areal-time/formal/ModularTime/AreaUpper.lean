import ModularTime.AreaDecision
import ModularTime.AreaSampler
import ModularTime.AreaRoot

/-! One estimator and one schedule, chosen before the state and area.
The input interface is a complete joint law of the commuting bits with its
Born second-moment identity and the local reference projection bound. -/
noncomputable section
namespace ModularTime.Gowdy.Design
open Real Finset Pair
set_option maxHeartbeats 1200000

variable {ι Ω H : Type*} [Fintype ι] [Fintype Ω]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {m B : ℕ} {L E δ : ℝ} {d h a b : ι → ℝ}

def responseAt (h α β : ι → ℝ) (x : ℝ) (i : ι) :=
  avg (freq (h i) x) (freq (h i/2) x) (α i) (β i)

structure Observation (m : ℕ) (ι Ω H : Type*) [Fintype ι] [Fintype Ω]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (b g : ι → ℝ) (E : ℝ) where
  A : Blocks (Fin m × ι) H
  ψ : H
  unit : ‖ψ‖ = 1
  budget : ∑ j, b j.2 * ‖A.Q j ψ‖^2 ≤ m*E/2
  p : Ω → ℝ
  y : Ω → Panel m ι
  bits : ∀ ω j, y ω j = 0 ∨ y ω j = 1
  nonneg : ∀ ω, 0 ≤ p ω
  mass : ∑ ω, p ω = 1
  born : ∀ w : ι → ℝ, (∑ ω, p ω*(full w (y ω) - ∑ i, w i*g i)^2) =
    ‖∑ j : Fin m × ι, (w j.2 / m) • A.B j ψ‖^2

/-- The only random choices made by the reader are the finite product
distribution prob n and the final binary measurement associated with
each distinct chosen label. Hidden labels are never used in score. -/
theorem upper (hm : 0 < (m:ℝ)) (hB : 0 < (B:ℝ)) (hL : 0 ≤ L)
    (hh : ∀ i, h i ∈ Set.Icc (0:ℝ) 1) (ha : ∀ i, a i ∈ Set.Icc (0:ℝ) (1/2))
    (hb : ∀ i, 0 < b i) (hd : ∀ i, 0 ≤ d i) (hE : ∀ i, b i*d i = E)
    (hr : root m ((m:ℝ)*B) (fun i => h i^2) a d δ) :
    ∃ n ∈ feasible m ((m:ℝ)*B), ∃ est : ℝ → ℝ,
      (∀ σ : Schedule m B ι, 0 ≤ prob n σ) ∧ (∑ σ : Schedule m B ι, prob n σ = 1) ∧
      ∀ x ∈ Set.Icc (0:ℝ) L, ∀ α β : ι → ℝ,
      (∀ i, |α i-1| ≤ a i) → (∀ i, |β i-1| ≤ a i) →
      ∀ O : Observation m ι Ω H b (responseAt h α β x) E,
      let v := residual d (excess δ (fun i => h i^2) a) n
      (∑ j : Ω × Schedule m B ι, O.p j.1*prob n j.2*(est (score v (O.y j.1) j.2)-x)^2)
        ≤ 3*(64*(freq 1 L)^4)^2*δ^2 := by
  obtain ⟨hδ,n,hn,_,hv⟩ := hr
  let u := excess δ (fun i => h i^2) a
  let v := residual d u n
  let w := weight d u n
  have hu (i : ι) : 0 ≤ u i := le_max_right _ _
  have hw (i : ι) : 0 ≤ w i := by
    have h₀ : 0 ≤ n i := hn.1.1 i
    exact mul_nonneg h₀ (div_nonneg (hu i) (add_nonneg zero_le_one (mul_nonneg (hd i) h₀)))
  have hsep : δ * strength h w = 1 + ∑ i, w i*a i := by
    have he := separation d n (fun i => h i^2) a δ
    rw [hv] at he
    exact he
  obtain ⟨est,hest⟩ := decision (Ω:=Ω × Schedule m B ι) hL hh hw (fun i => (ha i).1) hδ hsep
  refine ⟨n,hn,est,prob_nonneg hm hB hn,prob_one m B n,?_⟩
  intro x hx α β hα hβ O
  let g := responseAt h α β x
  let μ := ∑ i, w i * g i
  have hmass : (∑ j : Ω × Schedule m B ι, O.p j.1*prob n j.2) = 1 := by
    rw [Fintype.sum_prod_type]
    simp_rw [← mul_sum,prob_one,mul_one,O.mass]
  have hg (i : ι) : |g i-meter (h i) x| ≤ a i :=
    meter_bias (pos _ hx.1) (pos _ hx.1) (hα i) (hβ i) (ha i).2
  have ht := full_panel_bound O.A O.ψ O.unit hm hn hb hE hd hu O.budget
  have hs := sampled hm hB hn v O.y O.bits μ O.p O.nonneg O.mass
  change (∑ j : Ω × Schedule m B ι, O.p j.1*prob n j.2*(score v (O.y j.1) j.2-μ)^2) ≤
    (∑ ω, O.p ω*(full w (O.y ω) - ∑ i, w i*g i)^2) + ∑ i, n i*(v i)^2 at hs
  rw [O.born w] at hs
  have hv' : value d u n = 1 := hv
  exact hest x hx g (fun j => O.p j.1*prob n j.2) (fun j => score v (O.y j.1) j.2)
    (fun j => mul_nonneg (O.nonneg _) (prob_nonneg hm hB hn _)) hmass hg
    (hs.trans (ht.trans_eq (by rw [hv',mul_one])))

end ModularTime.Gowdy.Design
