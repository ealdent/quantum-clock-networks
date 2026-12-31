import ModularTime.AreaDesign

/-! Charged allocation. Fresh meters pay per harmonic (a = frequency,
h = 1). Shared meters have a = 0 and h = 1 + frequency / budget. -/
noncomputable section
namespace ModularTime.Gowdy.Design.Charge
open Real Finset
set_option maxHeartbeats 700000
variable {ι : Type*} [Fintype ι] {m T B : ℝ} {a h d u n z : ι → ℝ}

def allowed (m T B : ℝ) (a : ι → ℝ) : Set (ι → ℝ) :=
  feasible m T ∩ {n | ∑ i, a i*n i ≤ B}
def q (h d u n : ι → ℝ) (i : ι) := u i / (h i+d i*n i)
def w (h d u n : ι → ℝ) (i : ι) := n i * q h d u n i
def penalty (h d u n : ι → ℝ) := ∑ i, d i * (w h d u n i)^2

@[simp] theorem zero_fee (hB : 0 ≤ B) :
    allowed m T B (0 : ι → ℝ) = feasible m T := by
  ext n
  simp [allowed,hB]

theorem optimum (hm : 0 ≤ m) (hT : 0 ≤ T) (hB : 0 ≤ B)
    (hh : ∀ i, 0 < h i) (hd : ∀ i, 0 ≤ d i) (u a : ι → ℝ) :
    ∃ n ∈ allowed m T B a, IsMaxOn (signal h d u) (allowed m T B a) n := by
  have h0 : (0 : ι → ℝ) ∈ allowed m T B a :=
    ⟨⟨⟨le_rfl,fun _ => hm⟩,by simpa using hT⟩,by simpa using hB⟩
  have hc : IsCompact (allowed m T B a) :=
    compact.inter_right (isClosed_le (by fun_prop) continuous_const)
  apply hc.exists_isMaxOn ⟨0,h0⟩
  apply continuousOn_finset_sum
  intro i _
  refine ContinuousOn.div (by fun_prop) (by fun_prop) ?_
  intro x hx
  have hx0 : 0 ≤ x i := hx.1.1.1 i
  have := hd i
  have := hh i
  change h i + d i*x i ≠ 0
  positivity

theorem line (hn : n ∈ allowed m T B a) (hz : z ∈ allowed m T B a)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (fun i => n i + t*(z i - n i)) ∈ allowed m T B a := by
  refine ⟨segment hn.1 hz.1 ht,?_⟩
  change ∑ i, a i*(n i+t*(z i-n i)) ≤ B
  simp_rw [mul_add,mul_left_comm (a _) t,mul_sub]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum]
  have h₁ : ∑ i, a i*n i ≤ B := hn.2
  have h₂ : ∑ i, a i*z i ≤ B := hz.2
  linarith only [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h₁),
    mul_nonneg ht.1 (sub_nonneg.mpr h₂)]

theorem part (hh : ∀ i, 0 < h i) (hd : ∀ i, 0 ≤ d i)
    (hn : n ∈ feasible m T) (u : ι → ℝ) (i : ι) :
    d i*w h d u n i + h i*q h d u n i = u i := by
  have hn0 : 0 ≤ n i := hn.1.1 i
  have := hd i
  have := hh i
  have hp : 0 < h i+d i*n i := by positivity
  unfold w q
  field_simp
  ring

theorem target (h d u n : ι → ℝ) :
    ∑ i, w h d u n i * u i = signal h d u n := by
  unfold signal w q
  exact sum_congr rfl fun _ _ => by ring

theorem identity (hh : ∀ i, 0 < h i) (hd : ∀ i, 0 ≤ d i)
    (hn : n ∈ feasible m T) (u : ι → ℝ) :
    penalty h d u n + ∑ i, n i*h i*(q h d u n i)^2 = signal h d u n := by
  rw [penalty,← sum_add_distrib,← target]
  apply sum_congr rfl
  intro i _
  have h₁ := congrArg (fun x => x * w h d u n i) (part hh hd hn u i)
  unfold w at h₁ ⊢
  dsimp only at h₁
  linarith only [h₁]

theorem certificate (hh : ∀ i, 0 < h i) (hd : ∀ i, 0 ≤ d i)
    (hn : n ∈ allowed m T B a) (hmax : IsMaxOn (signal h d u) (allowed m T B a) n)
    (hz : z ∈ allowed m T B a) :
    penalty h d u n + ∑ i, z i*h i*(q h d u n i)^2 ≤ signal h d u n :=
  le_trans (add_le_add_left (directional (u:=u) hh hd hn.1 hz.1
    (fun _ ht => hmax (line hn hz ht))) _) (identity hh hd hn.1 u).le

end ModularTime.Gowdy.Design.Charge
