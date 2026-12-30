import TorusShortStable

/-! # The exact shear center and its energy in every retained section -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Clip.Short
open Filter Set
open LatticeCharge (Site idx)
open TorusUnitary (Path)
open AntiWick.Infinite (AllMode AllOcc neutral physical component vacuum vacuum_unit)
open AntiWick (Invariant)
open AntiWick.Infinite.Packet (Localized scaled observable)
open scoped Topology ContDiff InnerProductSpace ComplexConjugate
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1200000

variable {s c a : ℝ} {u : Atlas s c}
open AntiWick.Infinite.Packet.Chart (canonical canonical_eq unitFrame quantumFrame scaled_op
  scaled_symbol rawQ_scale rawP_scale)
open Homogeneous (datum datum_eq)
variable (b : ScaleTT.Frame) (ρ : TorusQuantum.Width) (ha : Window u a)

open TorusModuli (Hom)

def value (t : ℝ) : ℂ := ⟨0,t/(Real.sqrt 2 * ρ.val)⟩

def label (g : Fin 5) (t : ℝ) : Labels := Pi.single (.inl g : AllMode) (value ρ t)

theorem value_ne {t : ℝ} (ht : t ≠ 0) : value ρ t ≠ 0 := by
  intro h
  have hp := ρ.property
  exact div_ne_zero ht (by positivity : Real.sqrt 2 * ρ.val ≠ 0) (congrArg Complex.im h)

@[simp] theorem label_zero (g : Fin 5) : label ρ g 0 = 0 := by
  have hv : value ρ 0 = 0 := by apply Complex.ext <;> simp [value]
  rw [label,hv,Pi.single_zero]

theorem label_eq (g : Fin 5) (t : ℝ) :
    label ρ g t = canonical b ρ 0 (datum s g t).2.2 := by
  rw [canonical_eq,datum_eq]
  funext m
  rcases m with j|⟨i,f⟩
  · by_cases he : j = g
    · subst j
      apply Complex.ext <;> simp [encode,unitFrame,label,value]
    · apply Complex.ext <;> simp [encode,unitFrame,label,value,he]
  · cases f <;> apply Complex.ext <;> simp [encode,unitFrame,label,qr,pi]

theorem datum_norm (g : Fin 5) (s t : ℝ) : ‖(datum s g t).2.2‖ ≤ |t| := by
  rw [datum_eq,Prod.norm_def,max_le_iff]
  refine ⟨?_,by simp⟩
  change ‖t • (Pi.single g 1 : Hom)‖ ≤ |t|
  rw [norm_smul,Real.norm_eq_abs]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  by_cases hj : j = g
  · subst j; simp
  · simp [hj]

theorem recover_datum (g : Fin 5) {t : ℝ} (ht : |t| ≤ a/4) :
    data b ρ ha.pos 1 s (label ρ g t) = datum s g t := by
  have ht' : ‖(datum s g t).2.2‖ ≤ a/4 := (datum_norm g s t).trans ht
  have hz : ‖(0:Coord)‖ ≤ a/4 := by rw [norm_zero]; linarith [ha.pos]
  rw [label_eq (s:=s) b,canonical_eq]
  exact (recover (unitFrame b) ρ ha hz ht' s).trans (by simp [datum_eq])

#print axioms value_ne
#print axioms label_eq
#print axioms datum_norm
#print axioms recover_datum

end ADM.Quantum.TorusAtlas.Clip.Short
