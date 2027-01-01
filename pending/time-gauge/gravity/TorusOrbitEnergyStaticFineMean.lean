import TorusOrbitEnergyStaticFineJets

/-! # Averaged residuals and spatial interpolation at the refined exponents -/
noncomputable section
namespace ADM.Quantum.Osgood
open Filter Set MeasureTheory
open scoped Topology Uniformity ContDiff
open Real (exp log)
open LatticeCharge (Site idx)
open TensorForm (Index K K_pos K_ge_one)
open LatticeAtlas (envelope envelope_pos site budget coefficient loss loss_pos)
open TorusAtlas (Atlas Ball Coord wave shearUnit weaken weakCoord frame frame_pair)
open TorusAtlas.Clip (Slots slots Window domain domain_iff compact compactSet mem_compactSet)
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1100000
open TorusModuli (Hom)
variable {T D C B J a s c r t : ℝ} {u : Atlas s c} {w : Window u a} {e : Hom}
  {d y z : ChartState} {x p : Coord} {i : Site} {b : Band}
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {m n k : ℕ} {f g h : ChartState → R}

open TorusInterpolation (interpolate_exponent)
def FineMean (s a : ℝ) (n : ℕ) (f : ChartState → R) :=
  ∃ C ≥ (0:ℝ), ∀ d ∈ domain s a, avg (f d) ≤ C * fineRadius d ^ n

theorem FineMean.congr (hf : FineMean s a n f) (he : ∀ d ∈ domain s a, avg (g d) ≤ avg (f d)) :
    FineMean s a n g := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,fun d hd => (he d hd).trans (hf d hd)⟩

theorem Fine.mean (hf : Fine s a n f) : FineMean s a n f := by
  obtain ⟨C,hC,hf⟩ := hf.of_cap
  exact ⟨C,hC,fun d hd => (abs_le.mp (cap_average _ (hf d hd))).2⟩

theorem Fine.center (hf : Fine s a n f) :
    Fine s a n (fun d => LatticeExact.center (f d)) := by
  refine hf.sub ?_
  obtain ⟨C,hC,h⟩ := hf.of_cap
  intro js
  obtain ⟨B,hB⟩ := LatticeShear.fixed_bound (partials js 1)
  refine ⟨C * |B|,by positivity,fun d hd x => ?_⟩
  simp only [map_smul,smul_eq_mul,abs_mul]
  rw [mul_right_comm]
  exact mul_le_mul (cap_average _ (h d hd)) ((hB x).trans (le_abs_self _))
    (abs_nonneg _) (mul_nonneg hC (pow_nonneg (fineRadius_nonneg _) _))

theorem Fine.interpolate (hf : Fine s a 0 f)
    (hl : FineMean s a (n+n) (fun d => f d * f d)) (hm : 0 < m) (hmn : m < n) :
    Fine s a m f := by
  let A := fun i : ↥(domain s a) => f i.1
  let y := fun i : ↥(domain s a) => fineRadius i.1 ^ n
  have ha (js : List I) : ∃ B : ℝ, ∀ i x, |eval x (partials js (A i))| ≤ B := by
    obtain ⟨B,_,hh⟩ := hf js
    exact ⟨B,fun i x => by simpa [A] using hh i.1 i.2 x⟩
  have hb : ∃ B : ℝ, ∀ i, avg (A i * A i) ≤ B * y i ^ 2 := by
    obtain ⟨B,_,hh⟩ := hl
    exact ⟨B,fun i => by simpa only [pow_add,sq,A,y] using hh i.1 i.2⟩
  have hn : 0 < (n:ℝ) := by exact_mod_cast hm.trans hmn
  have hm' : (m:ℝ) < (n:ℝ) := by exact_mod_cast hmn
  intro js
  obtain ⟨C,hC,h⟩ := interpolate_exponent A y (fun i => pow_nonneg (fineRadius_nonneg _) _) ha hb js
    (β:=(m:ℝ)/n) (by positivity) ((div_lt_one hn).mpr hm')
  refine ⟨C,hC,fun d hd x => ?_⟩
  have ht := h ⟨d,hd⟩ x
  change |eval x (partials js (f d))| ≤ C * (fineRadius d ^ n) ^ ((m:ℝ)/n) at ht
  rwa [← Real.rpow_natCast_mul (fineRadius_nonneg _),
    mul_div_cancel₀ _ hn.ne',Real.rpow_natCast] at ht

theorem FineMean.direct (h : MeanCap s a n f) : FineMean s a (4*n) f := by
  obtain ⟨C,hC,hc⟩ := h
  exact ⟨C,hC,fun d hd => by rw [pow_mul,fineRadius_four]; exact hc d hd⟩

#print axioms Fine.mean
#print axioms Fine.interpolate
end ADM.Quantum.Osgood
