import GowdyDefectFamily
import GowdyUVRaw

/-! # The oscillatory matrix stays bounded, with asymptotically orthogonal columns -/
noncomputable section
namespace ADM.Gowdy.Defect
open Filter Set
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 215000
set_option synthInstance.maxSize 2250
set_option maxHeartbeats 1250000
set_option maxRecDepth 2300


abbrev Point := ℝ × ℝ
abbrev Sample := ℕ × Point
def near (z : Point) : Filter Sample := atTop ×ˢ 𝓝 z

variable {z : Point}

theorem at_point (z : Point) : Tendsto Prod.snd (near z) (𝓝 z) := tendsto_snd
theorem at_time (z : Point) : Tendsto (fun x : Sample => x.2.1) (near z) (𝓝 z.1) :=
  (continuous_fst.tendsto z).comp (at_point z)
theorem at_space (z : Point) : Tendsto (fun x : Sample => x.2.2) (near z) (𝓝 z.2) :=
  (continuous_snd.tendsto z).comp (at_point z)

theorem positive (hz : 0 < z.1) : ∀ᶠ x in near z, 0 < x.2.1 :=
  (at_time z).eventually (lt_mem_nhds hz)

def κ (x : Sample) := K x.1
def step (x : Sample) := UV.scaled (κ x) 1 x.2.1
def raw (x : Sample) := UV.raw 1 (κ x) 1 x.2.1

theorem k_limit (z : Point) : Tendsto κ (near z) atTop :=
  K_limit.comp tendsto_fst

theorem inv_limit (z : Point) : Tendsto (fun x => 1 / κ x) (near z) (𝓝 0) :=
  tendsto_const_nhds.div_atTop (k_limit z)

theorem excess_zero (hz : 0 < z.1) :
    Tendsto (fun x => UV.excess (κ x) (min 1 x.2.1)) (near z) (𝓝 0) := by
  have hp := lt_min zero_lt_one hz
  have hv := (inv_limit z).pow 2
  have h := hv.div (((tendsto_const_nhds (x:=(4:ℝ))).mul
    (((tendsto_const_nhds (x:=(1:ℝ))).min (at_time z)).pow 2))) (by positivity)
  simp only [zero_pow (by decide : 2 ≠ 0),zero_div] at h
  exact h.congr fun x => by simp only [Pi.div_apply,UV.excess]; ring

theorem tilt_zero (hz : 0 < z.1) :
    Tendsto (fun x => 2 * ‖(step x).beta‖) (near z) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ (excess_zero hz)
  filter_upwards [positive hz] with x ht
  have h := UV.beta_bound (K_pos x.1) zero_lt_one ht
  exact (le_div_iff₀' (by norm_num : (0:ℝ) < 2)).mp h

theorem diagonal_zero (hz : 0 < z.1) :
    Tendsto (fun x => (step x).a - (step x).d) (near z) (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun x => (step x).beta_real) (tilt_zero hz)

theorem opposite_zero (hz : 0 < z.1) :
    Tendsto (fun x => (step x).c + (step x).b) (near z) (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  exact squeeze_zero (fun _ => abs_nonneg _) (fun x => (step x).beta_imag) (tilt_zero hz)

def Bdd (z : Point) (f : Sample → ℝ) := ∃ C : ℝ, ∀ᶠ x in near z, |f x| ≤ C

theorem Bdd.of_limit {f : Sample → ℝ} {c : ℝ} (h : Tendsto f (near z) (𝓝 c)) : Bdd z f :=
  ⟨|c|+1,(h.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => le_of_lt h⟩

theorem Bdd.add {f g : Sample → ℝ} (hf : Bdd z f) (hg : Bdd z g) :
    Bdd z (fun x => f x + g x) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  exact ⟨C+D,(hC.and hD).mono fun _ h => (abs_add_le _ _).trans (add_le_add h.1 h.2)⟩

theorem Bdd.mul {f g : Sample → ℝ} (hf : Bdd z f) (hg : Bdd z g) :
    Bdd z (fun x => f x * g x) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C*D,?_⟩
  filter_upwards [hC,hD] with x hx hy
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem Bdd.neg {f : Sample → ℝ} (hf : Bdd z f) : Bdd z (fun x => -f x) := by
  simpa only [Bdd,abs_neg] using hf

theorem Bdd.times_zero {f g : Sample → ℝ} (hf : Bdd z f)
    (hg : Tendsto g (near z) (𝓝 0)) :
    Tendsto (fun x => f x * g x) (near z) (𝓝 0) := by
  obtain ⟨C,hC⟩ := hf
  have hb := isBoundedUnder_of_eventually_le (f:=near z) (u:=fun x => ‖f x‖) (a:=C)
    (by simpa only [Real.norm_eq_abs] using hC)
  exact (hg.zero_mul_isBoundedUnder_le (g:=f) hb).congr fun _ => mul_comm _ _

theorem Bdd.div_k {f : Sample → ℝ} (hf : Bdd z f) :
    Tendsto (fun x => f x / κ x) (near z) (𝓝 0) :=
  (hf.times_zero (inv_limit z)).congr fun _ => by ring


theorem entries (hz : 0 < z.1) :
    Bdd z (fun x => (step x).a) ∧ Bdd z (fun x => (step x).b) ∧
      Bdd z (fun x => (step x).c) ∧ Bdd z (fun x => (step x).d) := by
  have h : ∀ᶠ x in near z, |(step x).a| ≤ 2 ∧ |(step x).b| ≤ 2 ∧
      |(step x).c| ≤ 2 ∧ |(step x).d| ≤ 2 := by
    filter_upwards [positive hz,(excess_zero hz).eventually (gt_mem_nhds zero_lt_one)]
      with x ht he
    obtain ⟨hp,hv⟩ := UV.rows_upper (show 0 < κ x from K_pos _) zero_lt_one ht
    change UV.excess (κ x) (min 1 x.2.1) < 1 at he
    change (step x).a^2 + (step x).b^2 ≤ _ at hp
    change (step x).c^2 + (step x).d^2 ≤ _ at hv
    refine ⟨?_,?_,?_,?_⟩ <;> apply le_of_sq_le_sq _ (by norm_num) <;> rw [sq_abs] <;>
      nlinarith [sq_nonneg (step x).a,sq_nonneg (step x).b,sq_nonneg (step x).c,sq_nonneg (step x).d]
  exact ⟨⟨2,h.mono fun _ hx => hx.1⟩,⟨2,h.mono fun _ hx => hx.2.1⟩,
    ⟨2,h.mono fun _ hx => hx.2.2.1⟩,⟨2,h.mono fun _ hx => hx.2.2.2⟩⟩

#print axioms diagonal_zero
#print axioms entries

end ADM.Gowdy.Defect
