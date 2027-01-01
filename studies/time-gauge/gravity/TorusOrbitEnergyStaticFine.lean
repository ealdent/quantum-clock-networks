import TorusOrbitEnergyStaticOffset

/-! # The finer interpolation scale for the coupled constraints and gauge equations -/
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

/-- Three interpolation steps precede the Euler formula. Use units of
one thirty-second only for the linear size estimate. -/
def fineRadius (d : ChartState) := sizeTT d ^ ((1:ℝ)/32)

theorem fineRadius_nonneg (d : ChartState) : 0 ≤ fineRadius d :=
  Real.rpow_nonneg (sizeTT_nonneg _) _

theorem fineRadius_four (d : ChartState) : fineRadius d ^ 4 = radiusTT d := by
  rw [fineRadius,radiusTT,← Real.rpow_mul_natCast (sizeTT_nonneg _)]
  norm_num

theorem fineRadius_pow (d : ChartState) : fineRadius d ^ 32 = sizeTT d := by
  rw [show 32 = 4*8 from rfl,pow_mul,fineRadius_four,radiusTT_pow]

theorem fineRadius_bounded (s a : ℝ) : ∃ C ≥ 0, ∀ d ∈ domain s a, fineRadius d ≤ C := by
  obtain ⟨D,hD,hE⟩ := vacuum_range s a
  refine ⟨(Real.sqrt (timeBudget s a * (D / exp 1))) ^ ((1:ℝ)/32),
    Real.rpow_nonneg (Real.sqrt_nonneg _) _, fun d hd =>
      Real.rpow_le_rpow (sizeTT_nonneg _) (Real.sqrt_le_sqrt ?_) (by norm_num)⟩
  exact (comoving_bound hd).trans (mul_le_mul_of_nonneg_left (hE d hd) (timeBudget_pos _ _).le)

def FinePoint (s a : ℝ) (n : ℕ) (f : ChartState → R) :=
  ∃ C ≥ (0:ℝ), ∀ d ∈ domain s a, ∀ x, |eval x (f d)| ≤ C * fineRadius d ^ n

def Fine (s a : ℝ) (n : ℕ) (f : ChartState → R) :=
  ∀ js : List I, FinePoint s a n (fun d => partials js (f d))

theorem FinePoint.mono (hf : FinePoint s a n f) (hn : m ≤ n) : FinePoint s a m f := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨B,hB,hb⟩ := fineRadius_bounded s a
  refine ⟨C*B^(n-m),by positivity,fun d hd x => (hf d hd x).trans ?_⟩
  rw [mul_assoc C,← Nat.sub_add_cancel hn,pow_add,Nat.add_sub_cancel]
  have h := fineRadius_nonneg d
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h (hb d hd) _) (pow_nonneg h _)) hC

theorem FinePoint.add (hf : FinePoint s a n f) (hg : FinePoint s a n g) :
    FinePoint s a n (fun d => f d + g d) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨C+B,by positivity,fun d hd x => ?_⟩
  rw [map_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf d hd x) (hg d hd x))

theorem FinePoint.mul (hf : FinePoint s a m f) (hg : FinePoint s a n g) :
    FinePoint s a (m+n) (fun d => f d * g d) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨C*B,by positivity,fun d hd x => ?_⟩
  rw [map_mul,abs_mul,pow_add]
  have h := fineRadius_nonneg d
  exact (mul_le_mul (hf d hd x) (hg d hd x) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem FinePoint.scale {A : ChartState → ℝ} (hA : ∃ B, ∀ d ∈ domain s a, |A d| ≤ B)
    (hf : FinePoint s a n f) : FinePoint s a n (fun d => A d • f d) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨B,hB⟩ := hA
  refine ⟨|B| * C,by positivity,fun d hd x => ?_⟩
  rw [map_smul,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul ((hB d hd).trans (le_abs_self _)) (hf d hd x) (abs_nonneg _) (abs_nonneg _)

theorem FinePoint.congr (hf : FinePoint s a n f) (he : ∀ d ∈ domain s a, f d = g d) : FinePoint s a n g := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,fun d hd x => (he d hd) ▸ hf d hd x⟩

theorem JetBound.fine (h : JetBound s a n f) : Fine s a (4*n) f := by
  intro js
  obtain ⟨C,hC,hc⟩ := h js
  exact ⟨C,hC,fun d hd x => by rw [pow_mul,fineRadius_four]; exact hc d hd x⟩

theorem JetBound.fine0 (h : JetBound s a 0 f) : Fine s a 0 f := h.fine

theorem Fine.coarse (h : Fine s a (4*n) f) : JetBound s a n f := by
  intro js
  obtain ⟨C,hC,hc⟩ := h js
  refine ⟨C,hC,fun d hd x => ?_⟩
  simpa only [pow_mul,fineRadius_four] using hc d hd x

#print axioms fineRadius_pow
#print axioms JetBound.fine
#print axioms Fine.coarse
end ADM.Quantum.Osgood
