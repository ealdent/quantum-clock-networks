import ShiftSeparate
import InverseNull
import HalfDualProbe

/-! # Polynomial order bounds the response using actual squared spatial derivatives -/
noncomputable section
namespace ADM.Quantum.ShiftBound
open TorusSpace Wheeler HJ Filter Half Weight
open Shear (Frequencies gain)
open scoped Topology ContDiff
open Weight.OrderTest
open Reciprocal (smear)
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1100000

def Harmonic (n : ℕ) (f : R) := f = mode n ∨ f = partner n

def diff : ℕ → L → L
  | 0, a => a
  | j+1, a => diff j (region.space.d 0 a)

theorem partials (f g : R) :
    avg (chart.d 0 f * g) = -avg (f * chart.d 0 g) := by
  have h := stokes 0 (f*g)
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,mul_comm g] at h
  exact eq_neg_of_add_eq_zero_right h

theorem harmonic_base {n : ℕ} {f : R} (hf : Harmonic n f) (z : Q) (A : L) :
    (avg (f * region.read z A))^2 ≤ region.calculus.value z (A*A) := by
  have h : UnitBound f := by
    rcases hf with rfl|rfl
    · exact mode_bound n
    · exact partner_bound n
  have he : 0 ≤ avg (1 - f^2) :=
    KernelTrace.mean_nonneg _ (fun x => by
      rw [map_sub,map_one,map_pow]
      exact sub_nonneg.mpr ((sq_le_one_iff_abs_le_one _).mpr (h x)))
  rw [map_sub,avg_one] at he
  refine (KernelTrace.cauchy _ _).trans ?_
  change _ ≤ avg (region.read z (A*A))
  rw [map_mul (region.read z),← sq]
  exact mul_le_of_le_one_left (KernelTrace.avg_sq_nonneg _) (sub_nonneg.mp he)

theorem harmonic_step {n : ℕ} {f : R} (hf : Harmonic n f) (a : R) :
    ∃ g, Harmonic n g ∧ ((n:ℝ)*avg (f*a))^2 = avg (g*chart.d 0 a)^2 := by
  rcases hf with rfl|rfl
  · refine ⟨_,.inr rfl,?_⟩
    have e := partials (partner n) a
    rw [d_partner,smul_mul_assoc,map_smul,smul_eq_mul,neg_mul,neg_inj] at e
    rw [e]
  · refine ⟨_,.inl rfl,?_⟩
    have e := partials (mode n) a
    rw [d_mode,smul_mul_assoc,map_smul,smul_eq_mul] at e
    rw [e,neg_sq]

theorem harmonic_bound {n : ℕ} {f : R} (hf : Harmonic n f) (z : Q) (A : L) (j : ℕ) :
    ((n:ℝ)^j * region.calculus.value z (smear A f))^2 ≤
      region.calculus.value z (diff j A * diff j A) := by
  change ((n:ℝ)^j * avg (region.read z (region.constant f * A)))^2 ≤ _
  rw [map_mul (region.read z),Region.read_const]
  induction j generalizing f A with
  | zero => rw [pow_zero,one_mul,diff]; exact harmonic_base hf z A
  | succ j ih =>
    obtain ⟨g,hg,e⟩ := harmonic_step hf (region.read z A)
    rw [pow_succ _ j,mul_assoc,mul_pow,e,← mul_pow,← Region.read_space,diff]
    exact ih hg _

structure Observes (G : L → Prop) (A : L) : Prop where
  window : ∀ f, G (smear A f)
  energy : ∀ j, G (diff j A * diff j A)

variable {G : L → Prop} {A : L} (q : Observes G A)

theorem diff_pure {d : ℝ} (hA : Pure A d) (j : ℕ) : Pure (diff j A) d := by
  induction j generalizing A with
  | zero => exact hA
  | succ j ih => exact ih (Dual.top_pure_d hA)

theorem inverse_observed (hG : ∀ {a}, Low a → G a) : Observes G metric.w := by
  have k : Pure metric.w (-3/2) := by
    rw [pure_iff]
    intro z f
    rw [inverse_rate,mul_smul_comm,map_smul,smul_eq_mul]
  exact ⟨fun f => hG ⟨_,by norm_num,k f⟩,fun j =>
    hG ⟨_,by norm_num,((diff_pure k j).mul (diff_pure k j)).toEigen⟩⟩

def readout (q : Observes G A) : R →ₗ[ℝ] domain G where
  toFun f := label (q.window f)
  map_add' f h := by
    apply OrderTest.ext
    intro z
    change (label _).val.val z = (label _).val.val z + (label _).val.val z
    simp only [label_val,smear]
    change (avg (region.read z _):ℂ) = (avg (region.read z _):ℂ) + (avg (region.read z _):ℂ)
    simp only [map_add,add_mul,Complex.ofReal_add]
  map_smul' a f := by
    apply OrderTest.ext
    intro z
    rw [RingHom.id_apply]
    change (label _).val.val z = a • (label _).val.val z
    simp only [label_val,smear]
    change (avg (region.read z _):ℂ) = a • (avg (region.read z _):ℂ)
    rw [map_mul (region.read z),map_mul (region.read z),Region.read_const,Region.read_const,
      smul_mul_assoc,map_smul,Complex.real_smul,smul_eq_mul,Complex.ofReal_mul]

theorem readout_val (f : R) (z : Q) :
    (readout q f).val.val z = (avg (f * region.read z A):ℂ) := by
  rw [show readout q f = label (q.window f) from rfl,label_val]
  change (avg (region.read z (smear A f)):ℂ) = _
  rw [smear,map_mul (region.read z),Region.read_const]

theorem order_bound {n : ℕ} {f : R} (h : Harmonic n f) (j : ℕ) :
    Pointwise (label (q.energy j) - (((n:ℝ)^j)^2:ℝ) • square (readout q f)) := by
  intro z
  have e := harmonic_bound h z A j
  rw [mul_pow] at e
  refine ⟨_,sub_nonneg.mpr e,?_⟩
  change (label _).val.val z - (((n:ℝ)^j)^2:ℝ) • (square (label (q.window f))).val.val z = _
  rw [square,adj_label,times_val,label_val,label_val,Complex.ofReal_sub,
    Complex.ofReal_mul,Complex.real_smul,Complex.ofReal_pow (region.calculus.value z _),
    pow_two (↑(region.calculus.value z _) : ℂ)]

#print axioms harmonic_bound
#print axioms diff_pure
#print axioms inverse_observed
#print axioms readout_val
#print axioms order_bound
end ADM.Quantum.ShiftBound
