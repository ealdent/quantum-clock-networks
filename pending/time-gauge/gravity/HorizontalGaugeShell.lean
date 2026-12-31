import HorizontalGaugeBlocks

/-! # The Sobolev scales in the material Fourier test

With shell radius R = 4^j, the step in the weights is R^(5/2).
Take k = 2*(r-2). The three powers of R are r+3, r+1/2 and r-2.
No convergence of velocities of the whole configuration is needed. -/
noncomputable section
namespace ADM.MovingGauge.Horizontal
open Filter
open scoped Topology InnerProductSpace Matrix
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 180000
namespace Shell

variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def δ (j : ℕ) : ℝ := ((1:ℝ)/32)^j

theorem geometric (j : ℕ) : δ j ≤ ((1:ℝ)/4)^j :=
  pow_le_pow_left₀ (by norm_num) (by norm_num) _

def weight (j k : ℕ) : ℝ := ((2:ℝ)^j)^k

theorem cancel (j k : ℕ) : δ j * weight j (k+5) = weight j k := by
  rw [δ,weight,weight,pow_add,mul_left_comm,← pow_mul _ j 5,mul_comm j 5,pow_mul _ 5 j,← mul_pow]
  norm_num

structure Data (Ω E : Type) where
  Y : ℕ → Ω → E
  D : ℕ → Ω → E
  W : ℕ → Ω → E
  χ : Ω → ℝ
  dχ : Ω → ℝ
  unit : ∀ z, 0 < χ z ∧ χ z ≤ 1

def Data.blocks (d : Data Ω E) (k : ℕ) : Blocks Ω E where
  δ := δ
  scale j := ⟨by unfold δ; positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  small := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  a j z := weight j (k+5+5) • d.Y j z
  b j z := weight j (k+5) • d.D j z
  c j z := weight j k • d.W j z
  gate := d.χ
  gateRate := d.dχ
  unit := d.unit

variable {d : Data Ω E} {k j : ℕ} {z : Ω} {B : Ω → ℝ}

def square (k j : ℕ) (u : E) := ‖weight j k • u‖^2

theorem decay {u : ℕ → E} (h : Summable (fun j => square k j (u j))) :
    Tendsto (fun j => ‖weight j k • u j‖) atTop (𝓝 0) := by
  simpa only [square,Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    h.tendsto_atTop_zero.sqrt

theorem regular (hy : Summable fun j => square (k+5+5) j (d.Y j z))
    (hw : Summable fun j => square k j (d.W j z))
    (hd : Tendsto (fun j => square (k+5) j (d.D j z)) atTop (𝓝 (B z ^ 2)))
    (hb : 0 < B z) : (d.blocks k).Regular B z := by
  refine ⟨hb,decay hy,?_,decay hw⟩
  simpa only [Data.blocks,square,Real.sqrt_sq (norm_nonneg _),Real.sqrt_sq hb.le] using hd.sqrt

theorem variation {Y D : ℝ → E} {χ : ℝ → ℝ}
    (hy : Y 0 = d.Y j z) (hd : D 0 = d.D j z) (hg : χ 0 = d.χ z)
    (vy : HasDerivAt Y (d.D j z) 0) (vd : HasDerivAt D (d.W j z) 0)
    (vg : HasDerivAt χ (d.dχ z) 0) :
    HasDerivAt (fun t => δ j * (χ t *
      probe (weight j (k+5+5) • Y t) (weight j (k+5) • D t)))
        ((d.blocks k).response j z) 0 := by
  have h := (d.blocks k).has_variation (j:=j) (z:=z)
    (A:=fun t => weight j (k+5+5) • Y t) (B:=fun t => weight j (k+5) • D t)
    (by simp only [hy, Data.blocks]) (by simp only [hd, Data.blocks]) hg
    (vy.const_smul (weight j (k+5+5))) (vd.const_smul (weight j (k+5))) vg
  simp only [Data.blocks,smul_smul,cancel] at h
  exact h

#print axioms geometric
#print axioms regular
#print axioms variation
end Shell
end ADM.MovingGauge.Horizontal
