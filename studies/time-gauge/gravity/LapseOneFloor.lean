import LapseOneTails

/-! # Almost-sure lower envelope for any pair with nonzero total contact -/
noncomputable section
namespace ADM.LapseShell.One
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open MeasureTheory
set_option maxRecDepth 3500
open Torus TorusSpace
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  {s : Study R (Torus.State μ F)} {a d : Ω → ℝ} {l p : R} {c : ℝ}

variable {P Q : ℕ → R} {A B D G : ℕ → Ω → ℝ} {m j : ℕ}

omit [MeasurableSpace Ω] in
theorem large {z : Ω} {n : ℕ} (h : |A n z| ≤ 1) (hd : 0 ≤ c * D n z)
    (ht : |((n:ℝ)+1)^(m+2) * A n z| ≤ 1/2) :
    c * D n z ≤ 2 * scored A D c m n z := by
  have hn := (slope_bounds h (scale (m+2) n ^ 2)).2.2
  have hs := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs,mul_pow] at hs
  simp only [scale,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at hn
  have he : 1 ≤ 2 * slope (scale (m+2) n ^ 2) (A n z) := by
    unfold scale
    linarith only [hn,hs]
  rw [scored,probe,← mul_assoc]
  exact le_mul_of_one_le_left hd he

/-- With exponents independent of the sample, one of two measured Fourier quadratures
must eventually clear its inverse power threshold wherever their combined
oriented charge stays bounded away from zero. -/
theorem floor_ae (hp : Family s l P A D c) (hq : Family s l Q B G c)
    (hu : Growth (fun n => s.velocity l (P n)) m)
    (hv : Growth (fun n => s.velocity l (Q n)) j) :
    ∀ᵐ z ∂μ, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ε ≤ c * D n z + c * G n z →
        1/2 < |((n:ℝ)+1)^(m+2) * A n z| ∨
        1/2 < |((n:ℝ)+1)^(j+2) * B n z| := by
  filter_upwards [hp.tails hu,hq.tails hv] with z hz hz'
  intro ε hε
  have h₁ := hz.tendsto_atTop_zero.eventually (gt_mem_nhds (by linarith : (0:ℝ) < ε/4))
  have h₂ := hz'.tendsto_atTop_zero.eventually (gt_mem_nhds (by linarith : (0:ℝ) < ε/4))
  filter_upwards [h₁,h₂] with n hn hn' ht
  by_contra! h
  linarith only [ht,hn,hn',
    large (A:=A) (D:=D) ((hp.var n).bound z) (hp.sign n z) h.1,
    large (A:=B) (D:=G) ((hq.var n).bound z) (hq.sign n z) h.2]

def Rapid (a : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ᶠ n : ℕ in atTop, |((n:ℝ)+1)^k * a n| ≤ 1/2

theorem excluded (hp : Family s l P A D c) (hq : Family s l Q B G c)
    (hu : Growth (fun n => s.velocity l (P n)) m)
    (hv : Growth (fun n => s.velocity l (Q n)) j) :
    ∀ᵐ z ∂μ, Rapid (fun n => A n z) → Rapid (fun n => B n z) →
      ∀ ε : ℝ, 0 < ε → ¬ ∀ n, ε ≤ c * D n z + c * G n z := by
  filter_upwards [floor_ae hp hq hu hv] with z hz
  intro ha hb ε he ht
  obtain ⟨n,hn,hn'⟩ := ((hz ε he).and ((ha (m+2)).and (hb (j+2)))).exists
  exact (hn (ht n)).elim (not_lt.mpr hn'.1) (not_lt.mpr hn'.2)
#print axioms large
#print axioms floor_ae
#print axioms excluded

end ADM.LapseShell.One
