import TorusOrbitEnergyJets
import TorusInterpolationExponent
import TorusInterpolationChart

/-! # Recovering an arbitrary fixed derivative from the L² estimate -/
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
open TorusSpace (R eval avg chart Point)
open Contact (partials)
open TorusAtlas (Gauge)
variable {a s c : ℝ} {u : Atlas s c} {w : Window u a}
  {m n k : ℕ} {f g h : ChartState → R}


open TorusSpace (avg_one)
open TorusSpace.KernelTrace (mean_mono)
open TorusInterpolation (interpolate_exponent)

def MeanCap (s a : ℝ) (n : ℕ) (f : ChartState → R) :=
  ∃ C ≥ (0:ℝ), ∀ d ∈ domain s a, avg (f d) ≤ C * radiusTT d ^ n

theorem MeanCap.congr (hf : MeanCap s a n f) (he : ∀ d ∈ domain s a, avg (g d) ≤ avg (f d)) :
    MeanCap s a n g := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,fun d hd => (he d hd).trans (hf d hd)⟩

theorem cap_average (A : R) {M : ℝ} (h : ∀ x, |eval x A| ≤ M) :
    |avg A| ≤ M := by
  rw [abs_le]
  constructor
  · have hi : avg ((-M) • (1:R)) ≤ avg A :=
      mean_mono fun x => by simpa using (abs_le.mp (h x)).1
    simpa only [map_smul,avg_one,smul_eq_mul,mul_one] using hi
  have hi : avg A ≤ avg (M • (1:R)) :=
    mean_mono fun x => by simpa using (abs_le.mp (h x)).2
  simpa only [map_smul,avg_one,smul_eq_mul,mul_one] using hi

theorem JetBound.mean (hf : JetBound s a n f) : MeanCap s a n f := by
  obtain ⟨C,hC,hf⟩ := hf.of_cap
  exact ⟨C,hC,fun d hd => (abs_le.mp (cap_average _ (hf d hd))).2⟩

theorem JetBound.center (hf : JetBound s a n f) :
    JetBound s a n (fun d => LatticeExact.center (f d)) := by
  refine hf.sub ?_
  obtain ⟨C,hC,h⟩ := hf.of_cap
  intro js
  obtain ⟨B,hB⟩ := LatticeShear.fixed_bound (partials js 1)
  refine ⟨C * |B|,by positivity,fun d hd x => ?_⟩
  simp only [map_smul,smul_eq_mul,abs_mul]
  rw [mul_right_comm]
  exact mul_le_mul (cap_average _ (h d hd)) ((hB x).trans (le_abs_self _))
    (abs_nonneg _) (mul_nonneg hC (pow_nonneg (radiusTT_nonneg _) _))

theorem JetBound.interpolate (hf : JetBound s a 0 f)
    (hl : MeanCap s a (n+n) (fun d => f d * f d)) (hm : 0 < m) (hmn : m < n) :
    JetBound s a m f := by
  let A := fun i : ↥(domain s a) => f i.1
  let y := fun i : ↥(domain s a) => radiusTT i.1 ^ n
  have ha (js : List I) : ∃ B : ℝ, ∀ i x, |eval x (partials js (A i))| ≤ B := by
    obtain ⟨B,_,hh⟩ := hf js
    exact ⟨B,fun i x => by simpa [A] using hh i.1 i.2 x⟩
  have hb : ∃ B : ℝ, ∀ i, avg (A i * A i) ≤ B * y i ^ 2 := by
    obtain ⟨B,_,hh⟩ := hl
    exact ⟨B,fun i => by simpa only [pow_add,sq,A,y] using hh i.1 i.2⟩
  have hn : 0 < (n:ℝ) := by exact_mod_cast hm.trans hmn
  have hm' : (m:ℝ) < (n:ℝ) := by exact_mod_cast hmn
  intro js
  obtain ⟨C,hC,h⟩ := interpolate_exponent A y (fun i => pow_nonneg (radiusTT_nonneg _) _) ha hb js
    (β:=(m:ℝ)/n) (by positivity) ((div_lt_one hn).mpr hm')
  refine ⟨C,hC,fun d hd x => ?_⟩
  have ht := h ⟨d,hd⟩ x
  change |eval x (partials js (f d))| ≤ C * (radiusTT d ^ n) ^ ((m:ℝ)/n) at ht
  rwa [← Real.rpow_natCast_mul (radiusTT_nonneg _),
    mul_div_cancel₀ _ hn.ne',Real.rpow_natCast] at ht

#print axioms JetBound.mean
#print axioms JetBound.center
#print axioms JetBound.interpolate
end ADM.Quantum.Osgood
