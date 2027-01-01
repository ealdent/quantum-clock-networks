import TorusCanonicalTidalCreation

/-! The real-plane normalization holds as a vector identity on the actual
number domain. A standing field need not take neutral vectors to neutral vectors. -/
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
open AntiWick.Infinite (Space neutral)

def lower (i : Site) (j : Fin 2) (x : Space) : Space :=
  entry j true • fullAnnihilate (.inr (i,true)) x +
    entry j false • fullAnnihilate (.inr (i,false)) x

def raise (i : Site) (j : Fin 2) (x : Space) : Space :=
  conj (entry j true) • fullCreate (.inr (i,true)) x +
    conj (entry j false) • fullCreate (.inr (i,false)) x

theorem lower_row {U : Motion} {a b : ℂ} (h : Row U i a b) (j : Fin 2)
    {x : Space} (hx : regular x) :
    lower i j (U x) = U (a • lower i j x + b • raise i j x) := by
  rw [lower,lower,raise,h.lower _ _ hx,h.lower _ _ hx,entry_conj,entry_conj,
    ← map_smul,← map_smul,← map_add]
  apply congrArg U
  simp only [Bool.not_true,Bool.not_false]
  module

theorem raise_row {U : Motion} {a b : ℂ} (h : Row U i a b) (j : Fin 2)
    {x : Space} (hx : regular x) :
    raise i j (U x) = U (conj a • raise i j x + conj b • lower i j x) := by
  rw [raise,raise,lower,h.raise _ _ hx,h.raise _ _ hx,entry_conj,entry_conj,
    ← map_smul,← map_smul,← map_add]
  apply congrArg U
  simp only [Bool.not_true,Bool.not_false]
  module

def canonicalQ (h : ℝ) (i : Site) (j : Fin 2) (x : Space) : Space :=
  (Real.sqrt (h/2) : ℂ) • (lower i j x + raise i j x)

def canonicalP (h : ℝ) (i : Site) (j : Fin 2) (x : Space) : Space :=
  (Real.sqrt (h/2) : ℂ) • Complex.I • (raise i j x - lower i j x)

theorem plane_row {U : Motion} {d : ℝ} (hr : Row U i (sendA d t) (sendB d t))
    (h : ℝ) (j : Fin 2) {x : Space} (hx : regular x) :
    canonicalQ h i j (U x) =
        U ((exp (-t):ℂ) • canonicalQ h i j x - (d:ℂ) • canonicalP h i j x) ∧
    canonicalP h i j (U x) = U ((exp t:ℂ) • canonicalP h i j x) := by
  simp only [canonicalQ,canonicalP,lower_row hr j hx,raise_row hr j hx,
    ← map_add,← map_sub,← map_smul]
  constructor
  all_goals
    apply congrArg U
    simp only [sendA,sendB,map_div₀,map_ofNat,map_add,map_sub,map_mul,
      Complex.conj_ofReal,Complex.conj_I]
    module

#print axioms lower_row
#print axioms raise_row
#print axioms plane_row
end ADM.Quantum.Osgood.Quadratic.Canonical.Weyl
