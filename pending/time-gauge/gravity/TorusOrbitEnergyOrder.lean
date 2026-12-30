import TorusOrbitEnergyTransport
import TorusInterpolation
import TorusInterpolationFlat
import TorusLinearCenter

/-! # Uniform calculus for the nonlinear constraints in spatial derivatives -/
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
variable {a s c : ℝ} {u : Atlas s c} {w : Window u a} {d : ChartState}
  {m n k : ℕ} {f g h : ChartState → R}


/-- The eighth root makes all interpolation exponents integral. -/
def radiusTT (d : ChartState) := sizeTT d ^ ((1:ℝ)/8)

theorem radiusTT_nonneg (d : ChartState) : 0 ≤ radiusTT d :=
  Real.rpow_nonneg (sizeTT_nonneg _) _

theorem radiusTT_pow (d : ChartState) : radiusTT d ^ 8 = sizeTT d := by
  rw [radiusTT,← Real.rpow_mul_natCast (sizeTT_nonneg _)]
  norm_num

theorem radiusTT_bounded (s a : ℝ) : ∃ C ≥ 0, ∀ d ∈ domain s a, radiusTT d ≤ C := by
  obtain ⟨D,hD,hE⟩ := vacuum_range s a
  refine ⟨(Real.sqrt (timeBudget s a * (D / exp 1))) ^ ((1:ℝ)/8),
    Real.rpow_nonneg (Real.sqrt_nonneg _) _, fun d hd =>
      Real.rpow_le_rpow (sizeTT_nonneg _) (Real.sqrt_le_sqrt ?_) (by norm_num)⟩
  exact (comoving_bound hd).trans (mul_le_mul_of_nonneg_left (hE d hd) (timeBudget_pos _ _).le)

def CapAt (s a : ℝ) (n : ℕ) (f : ChartState → R) :=
  ∃ C ≥ (0:ℝ), ∀ d ∈ domain s a, ∀ x, |eval x (f d)| ≤ C * radiusTT d ^ n

def JetBound (s a : ℝ) (n : ℕ) (f : ChartState → R) :=
  ∀ js : List I, CapAt s a n (fun d => partials js (f d))

theorem CapAt.mono (hf : CapAt s a n f) (hn : m ≤ n) : CapAt s a m f := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨B,hB,hb⟩ := radiusTT_bounded s a
  refine ⟨C*B^(n-m),by positivity,fun d hd x => (hf d hd x).trans ?_⟩
  rw [mul_assoc C,← Nat.sub_add_cancel hn,pow_add,Nat.add_sub_cancel]
  have h := radiusTT_nonneg d
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h (hb d hd) _) (pow_nonneg h _)) hC

theorem CapAt.add (hf : CapAt s a n f) (hg : CapAt s a n g) :
    CapAt s a n (fun d => f d + g d) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨C+B,by positivity,fun d hd x => ?_⟩
  rw [map_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hf d hd x) (hg d hd x))

theorem CapAt.mul (hf : CapAt s a m f) (hg : CapAt s a n g) :
    CapAt s a (m+n) (fun d => f d * g d) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨B,hB,hg⟩ := hg
  refine ⟨C*B,by positivity,fun d hd x => ?_⟩
  rw [map_mul,abs_mul,pow_add]
  have h := radiusTT_nonneg d
  exact (mul_le_mul (hf d hd x) (hg d hd x) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem CapAt.scale {A : ChartState → ℝ} (hA : ∃ B, ∀ d ∈ domain s a, |A d| ≤ B)
    (hf : CapAt s a n f) : CapAt s a n (fun d => A d • f d) := by
  obtain ⟨C,hC,hf⟩ := hf
  obtain ⟨B,hB⟩ := hA
  refine ⟨|B| * C,by positivity,fun d hd x => ?_⟩
  rw [map_smul,smul_eq_mul,abs_mul,mul_assoc]
  exact mul_le_mul ((hB d hd).trans (le_abs_self _)) (hf d hd x) (abs_nonneg _) (abs_nonneg _)

theorem CapAt.congr (hf : CapAt s a n f) (he : ∀ d ∈ domain s a, f d = g d) : CapAt s a n g := by
  obtain ⟨C,hC,hf⟩ := hf
  exact ⟨C,hC,fun d hd x => (he d hd) ▸ hf d hd x⟩

#print axioms radiusTT_pow
#print axioms CapAt.mul
end ADM.Quantum.Osgood
