import TorusGravitonBase

/-! # Position and momentum derivatives in a frequency-matched frame -/
noncomputable section
namespace ADM.Quantum.Osgood.Pair
open Filter Set
open LatticeCharge (Site)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

open AntiWick (Fock)
open AntiWick.Infinite (AllMode neutral embed)
open AntiWick.Infinite.Packet (Labels)
open TorusAtlas (Atlas weaken)
open TorusAtlas.Clip (Window domain rawQ rawP)
open TorusQuantum (Mode)
open Real (exp)
open Noise
variable {s c a t J D : ℝ} {u : Atlas s c} {w : Window u a}
  {β : ScaleTT.Frame} {ρ : TorusQuantum.Width} {S : Finset Site} {e : ChartState → ℝ}
  {F G : Probe (Mode S)}

private def qScale (s : ℝ) (ρ : TorusQuantum.Width) : Band → ℝ
  | .inl _ => Real.sqrt 2 / ρ.val
  | .inr i => (width s i)⁻¹

private def pScale (s : ℝ) (ρ : TorusQuantum.Width) : Band → ℝ
  | .inl _ => Real.sqrt 2 * ρ.val
  | .inr i => width s i

private def scaleCost (s : ℝ) (ρ : TorusQuantum.Width) :=
  (Real.sqrt 2 / ρ.val)^2 + (Real.sqrt 2 * ρ.val)^2 + 2 / (exp s)^2 + (exp s)^2 / 2

private theorem scales (s : ℝ) (ρ : TorusQuantum.Width) (b : Band) :
    bandFreq b * qScale s ρ b ^ 2 ≤ scaleCost s ρ ∧
    bandFreq b * pScale s ρ b ^ 2 ≤ scaleCost s ρ * bandFreq b ^ 2 := by
  have hq := sq_nonneg (Real.sqrt 2 / ρ.val)
  have hp := sq_nonneg (Real.sqrt 2 * ρ.val)
  have hm : 0 ≤ 2 / exp s ^ 2 := by positivity
  have hn : 0 ≤ exp s ^ 2 / 2 := by positivity
  cases b with
  | inl g =>
    simp only [bandFreq, qScale, pScale, one_mul, one_pow, mul_one, scaleCost]
    constructor <;> linarith only [hq,hp,hm,hn]
  | inr i =>
    have hk := siteFreq_pos i
    have he := Real.exp_pos s
    simp only [bandFreq,qScale,pScale,inv_pow,width,mul_pow,
      Real.sq_sqrt (by positivity : 0 ≤ siteFreq i / 2)]
    constructor
    · calc
        _ = 2 / exp s ^ 2 := by field_simp
        _ ≤ _ := by unfold scaleCost; linarith only [hq,hp,hn]
    calc
      _ = exp s ^ 2 / 2 * siteFreq i ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by unfold scaleCost; linarith only [hq,hp,hm]) (sq_nonneg _)

private def axisBound (s : ℝ) (ρ : TorusQuantum.Width) (J : ℝ) (L : Differential) (b : Band) :=
  qScale s ρ b * (J * posBand L b) + pScale s ρ b * (J * momBand L b)

private theorem raw_split (hw : Matched s β) (hj : ClipBound a J)
    (ρ : TorusQuantum.Width) (z : Labels) (j : AllMode) (L : Differential) :
    |L (rawDirection β ρ a z j 1)| ≤ axisBound s ρ J L (band j) ∧
    |L (rawDirection β ρ a z j Complex.I)| ≤ axisBound s ρ J L (band j) := by
  let x := rawQ β ρ 1 z
  let p := rawP β ρ 1 z
  rcases j with g|⟨i,b⟩
  · have hq : rawDirection β ρ a z (.inl g) 1 =
        (Real.sqrt 2 / ρ.val) • ((0,clipSingle a x g,0) : ChartState) := by
      simp [x,rawDirection,shearX,shearP]
    have hp : rawDirection β ρ a z (.inl g) Complex.I =
        (Real.sqrt 2 * ρ.val) • ((0,0,clipSingle a p g) : ChartState) := by
      simp [p,rawDirection,shearX,shearP]
    have hr := ρ.property
    have h₁ : 0 ≤ Real.sqrt 2 / ρ.val := by positivity
    have h₂ : 0 ≤ Real.sqrt 2 * ρ.val := by positivity
    simp only [hq,hp,map_smul,smul_eq_mul,band,axisBound,qScale,pScale,abs_mul,
      abs_of_nonneg h₁,abs_of_nonneg h₂]
    exact ⟨(mul_le_mul_of_nonneg_left (hj.test L x (.inl g) 0).1 h₁).trans
      (le_add_of_nonneg_right (mul_nonneg h₂ (mul_nonneg hj.nonnegative (momBand_nonneg _ _)))),
      (mul_le_mul_of_nonneg_left (hj.test L p (.inl g) 0).2 h₂).trans
      (le_add_of_nonneg_left (mul_nonneg h₁ (mul_nonneg hj.nonnegative (posBand_nonneg _ _))))⟩
  have hb : |chirality b| = 1 := by cases b <;> norm_num [chirality]
  have hv := width_pos s i
  rw [real_wave_axis,imag_wave_axis]
  simp only [band,axisBound,qScale,pScale,hw i,map_smul,smul_eq_mul,map_add]
  constructor
  · refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_neg,hb,one_mul,abs_inv,abs_of_pos hv]
    exact add_le_add (mul_le_mul_of_nonneg_left (hj.test L x (.inr i) 0).1 (inv_pos.mpr hv).le)
      (mul_le_mul_of_nonneg_left (hj.test L p (.inr i) 1).2 hv.le)
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul,hb,one_mul,abs_inv,abs_of_pos hv]
  exact add_le_add (mul_le_mul_of_nonneg_left (hj.test L x (.inr i) 1).1 (inv_pos.mpr hv).le)
    (mul_le_mul_of_nonneg_left (hj.test L p (.inr i) 0).2 hv.le)

def gradientFactor (s : ℝ) (ρ : TorusQuantum.Width) (J : ℝ) := 2 * scaleCost s ρ * J^2

theorem gradientFactor_nonneg (s : ℝ) (ρ : TorusQuantum.Width) (J : ℝ) :
    0 ≤ gradientFactor s ρ J := by
  unfold gradientFactor scaleCost
  positivity

/-- Multiplying the squared derivative by the frequency leaves one extra
frequency on the momentum component only. -/
def weightedSquare (L : Differential) (b : Band) :=
  posBand L b ^ 2 + bandFreq b ^ 2 * momBand L b ^ 2

private theorem axis_squared (s : ℝ) (ρ : TorusQuantum.Width) (J : ℝ)
    (L : Differential) (b : Band) :
    bandFreq b * axisBound s ρ J L b ^ 2 ≤ gradientFactor s ρ J * weightedSquare L b := by
  obtain ⟨hq,hp⟩ := scales s ρ b
  unfold axisBound gradientFactor weightedSquare
  refine (mul_le_mul_of_nonneg_left add_sq_le (bandFreq_pos b).le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hq (sq_nonneg (J * posBand L b)),
    mul_le_mul_of_nonneg_right hp (sq_nonneg (J * momBand L b))]

theorem matched_gradient (h : Realizes β ρ w S t e F) (ht : |t| ≤ a) (he : SmoothOn s a e)
    (hw : Matched s β) (hj : ClipBound a J) (z : Labels) (i : Mode S) :
    bandFreq (band (embed S i)) *
        ‖((h.bdd.dilate β.positive.le).symbol.grad i).val (z ∘ embed S)‖^2 ≤
      (β.hbar * gradientFactor s ρ J) *
        weightedSquare (energyJet e (weaken (slicePoint β ρ w S t (β.unit • z))))
          (band (embed S i)) := by
  let L := energyJet e (weaken (slicePoint β ρ w S t (β.unit • z)))
  obtain ⟨hx,hy⟩ := raw_split hw hj ρ (β.unit • z) (embed S i) L
  rw [grad_units h.bdd β.positive.le,norm_mul,Complex.norm_real,Real.norm_of_nonneg β.positive.le,
    mul_pow,mul_left_comm _ (β.unit^2),ScaleTT.Frame.hbar,mul_assoc (β.unit^2)]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [show β.unit • (z ∘ embed S) = (β.unit • z) ∘ embed S from rfl,
    wirtinger h.bdd i _ (h.quad ht he (β.unit • z) i 1)
    (h.quad ht he (β.unit • z) i Complex.I)]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (abs_gradient hx hy) 2) (bandFreq_pos _).le).trans (axis_squared _ _ _ _ _)

#print axioms gradientFactor_nonneg
#print axioms matched_gradient

end ADM.Quantum.Osgood.Pair
