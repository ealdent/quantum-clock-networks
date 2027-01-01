import TorusCanonicalTidalNormalize
import TorusCanonicalConventionBase
import TorusClipEncode

/-! The chart is sine-first, while the signed Weyl plane is cosine-first. -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
open scoped Real ComplexConjugate
open ADM.Slice.Tidal
open HJ.Flow
open LatticeCharge (Site idx)
open Pair (width gain Matched)
open Real (exp)
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 3300
set_option synthInstance.maxHeartbeats 300000

variable {s c t h ω : ℝ} {β : ScaleTT.Frame} {i : Site}
open TorusAtlas.Clip (Labels rawQ rawP)
open LatticeAtlas (envelope)

/-- Chart standing annihilation coordinates, sine first and cosine second. -/
def standing (z : Bool → ℂ) (j : Fin 2) : ℂ :=
  (if j = 0 then z true + z false else -Complex.I * (z true - z false)) / (Real.sqrt 2 : ℂ)

/-- The signed geometric convention of `Mode.signedCreation`, on lowering coordinates. -/
def traveling (a : Fin 2 → ℂ) (b : Bool) : ℂ :=
  (a 1 - Fock.Convention.factor b * a 0) / (Real.sqrt 2 : ℂ)

theorem root_two : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (by norm_num),Complex.ofReal_ofNat]

theorem traveling_standing (z : Bool → ℂ) (b : Bool) :
    traveling (standing z) b = conj (Fock.Convention.factor b) * z b := by
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  cases b <;> simp [standing,traveling,Fock.Convention.factor] <;> field_simp
  · linear_combination (-z false) * root_two
  · linear_combination (z true) * root_two

/-- This is the same ordered pair of coefficients as on `(meter_spec ...).rows`. -/
def pairMap (s c t : ℝ) (i : Site) (z : Bool → ℂ) (b : Bool) : ℂ :=
  (geometry s c t).p i * z b + (geometry s c t).q i * conj (z (!b))

theorem standing_pair (s c t : ℝ) (i : Site) (z : Bool → ℂ) (j : Fin 2) :
    standing (pairMap s c t i z) j = row s c t i (standing z j) := by
  fin_cases j <;> simp [standing,pairMap,row] <;> ring

theorem pair_phase (s c t : ℝ) (i : Site) (z : Bool → ℂ) (b : Bool) :
    pairMap s c t i (fun d => Fock.Convention.factor d * z d) b = Fock.Convention.factor b * pairMap s c t i z b := by
  cases b <;> simp [pairMap,Fock.Convention.factor] <;> ring

def labels (z : Labels) (i : Site) (b : Bool) : ℂ := z (.inr (i,b))

theorem scale_unit (β : ScaleTT.Frame) : Real.sqrt (2*β.hbar) = Real.sqrt 2 * β.unit := by
  rw [ScaleTT.Frame.hbar,Real.sqrt_mul (by norm_num),Real.sqrt_sq β.positive.le]

theorem raw_plane (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (z : Labels) (i : Site)
    (j : Fin 2) :
    Complex.mk (β.width i * (envelope (idx i j) * (rawQ β ρ β.unit z).2 i j))
      ((envelope (idx i j) * (rawP β ρ β.unit z).2 i j) / β.width i) =
      (Real.sqrt (2*β.hbar) : ℂ) * standing (labels z i) j := by
  have hw := β.pos i
  have he := LatticeAtlas.envelope_pos (idx i 0)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hr : envelope (idx i j) = envelope (idx i 0) := by rfl
  rw [hr,scale_unit,Complex.ofReal_mul,standing,
    mul_comm (Real.sqrt 2 : ℂ),mul_assoc,mul_div_cancel₀ _ hn]
  fin_cases j <;> apply Complex.ext <;>
    simp [rawQ,rawP,TorusAtlas.Clip.sumLabel,TorusAtlas.Clip.diffLabel,labels] <;> field_simp <;> ring

#print axioms traveling_standing
#print axioms standing_pair
#print axioms pair_phase
#print axioms raw_plane
end ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
