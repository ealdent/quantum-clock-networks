import ExpandingExcitation
import ExpandingReading
import OscillatorCore
import WeightDomain

/-! # Actual clock and matter cylinder maps into the ADM test space -/
noncomputable section
namespace ADM.Quantum.Response
open TorusSpace Wheeler HJ Retarded
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1100000

open HalfFock
open HalfFock.Oscillator (amp)

def coordinate (m : ℝ) (z : Q) := (amp m)⁻¹ • (sigma z * phi z)

theorem coordinate_full {m : ℝ} (hm : 0 < m) (z : Q) (h : R) :
    coordinate m (fixed z (amp m • (nu z * h))) = h := by
  have e : 0 < amp m := Real.sqrt_pos.mpr (Oscillator.floor_pos hm)
  rw [coordinate,fixed_sigma,show phi (fixed z (amp m • (nu z * h))) = amp m • (nu z*h)
    from rfl,mul_smul_comm,← mul_assoc,mul_comm (sigma z),nu_sigma,one_mul,
    inv_smul_smul₀ e.ne']

theorem coord_probe (m : ℝ) (z : Q) (f : R) : B f (coordinate m z) =
    ((amp m:ℂ))⁻¹ * (region.calculus.value z (probe f):ℂ) := by
  rw [coordinate,B_smul,Complex.ofReal_inv,HalfFock.B]
  congr 2
  apply congrArg avg
  rw [probe,Weight.smearedHalf,map_mul,map_mul,Region.read_const,read_scalar,mul_assoc]
  rfl

theorem coord_clock (z : Q) (f : R) :
    B f (sigma z) = (region.calculus.value z (Weight.smearedHalf f):ℂ) := by
  rw [HalfFock.B]
  congr 1

structure Label where
  atQ : Q → R
  test : R → L
  scale : ℂ
  matchAt : ∀ z f, B f (atQ z) = scale * (region.calculus.value z (test f):ℂ)

def matter (m : ℝ) : Label := ⟨coordinate m,probe,(amp m:ℂ)⁻¹,coord_probe m⟩
def clockLabel : Label := ⟨sigma,Weight.smearedHalf,1,fun z f => by rw [one_mul,coord_clock]⟩

namespace Label
variable (a : Label)

theorem represent (p : P) : ∃ w : Wave, ∀ z, w.val z = p.val (a.atQ z) := by
  induction p using polys_induction with
  | constant c =>
    refine ⟨c • seed,fun z => ?_⟩
    change c * seed.val z = c
    rw [seed_apply,mul_one]
  | add p q ih ik =>
    obtain ⟨v,h⟩ := ih
    obtain ⟨w,k⟩ := ik
    exact ⟨v+w,fun z => congrArg₂ (· + ·) (h z) (k z)⟩
  | step f p ih =>
    obtain ⟨v,h⟩ := ih
    refine ⟨a.scale • mult (a.test f) v,fun z => ?_⟩
    change a.scale * (mult (a.test f) v).val z = B f (a.atQ z) * p.val (a.atQ z)
    rw [mult_apply,h,a.matchAt,mul_assoc]

def pull : P →ₗ[ℂ] Wave where
  toFun p := ⟨fun z => p.val (a.atQ z), by
    obtain ⟨w,e⟩ := a.represent p
    rw [← funext e]
    exact w.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem pull_at (p : P) (z : Q) : (a.pull p).val z = p.val (a.atQ z) := rfl

theorem pull_lit (c : ℂ) : a.pull (lit c) = c • seed :=
  Subtype.ext (funext fun z => by change c = c * seed.val z; rw [seed_apply,mul_one])

theorem pull_step (f : R) (p : P) :
    a.pull (HalfFock.field f * p) = a.scale • mult (a.test f) (a.pull p) := by
  apply Subtype.ext
  funext z
  change B f (a.atQ z) * p.val (a.atQ z) = a.scale * (mult _ _).val z
  rw [mult_apply,pull_at,a.matchAt,mul_assoc]

end Label

theorem matter_injective {m : ℝ} (hm : 0 < m) (z : Q) :
    Function.Injective (matter m).pull := by
  intro p q e
  apply HalfFock.ext
  intro h
  rw [← coordinate_full hm z h]
  exact congrArg (fun w : Wave => w.val (fixed z (amp m • (nu z*h)))) e

#print axioms coordinate_full
#print axioms coord_probe
#print axioms coord_clock
#print axioms Label.represent
#print axioms Label.pull_step
#print axioms matter_injective

end ADM.Quantum.Response
