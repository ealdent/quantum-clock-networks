import ForcedMinor
import ForcedLowerBase

/-! # The complementary minors for all three cyclic axis pairs -/
noncomputable section
namespace ADM.Quantum.Forced
open TorusSpace Wheeler HJ
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 850000

private theorem minor_transfer (z : Q) (i j k : I)
    (e : ∀ q : Tensor R, Sym q →
      cof q i i * cof q j j - (cof q i j)^2 = det q * q k k) :
    (g z).b i i * (g z).b j j - ((g z).b i j)^2 = ((g z).w)^2 * (g z).q k k := by
  have b : (g z).b = ((g z).w * (g z).w) • cof (g z).q := rfl
  rw [b]
  simp only [Pi.smul_apply,smul_eq_mul]
  calc
    _ = ((g z).w)^4 * (cof (g z).q i i * cof (g z).q j j - (cof (g z).q i j)^2) := by ring
    _ = ((g z).v * (g z).w)^2 * (((g z).w)^2 * (g z).q k k) := by
      rw [e _ (g z).sq,← g_square]
      ring
    _ = _ := by rw [(g z).volume,one_pow,one_mul]

theorem minor_00 (z : Q) :
    (g z).b 1 1 * (g z).b 2 2 - ((g z).b 1 2)^2 = ((g z).w)^2 * (g z).q 0 0 := by
  apply minor_transfer
  intro q hs
  change (q 0 0 * q 2 2 - q 0 2 * q 2 0) * (q 0 0 * q 1 1 - q 0 1 * q 1 0) -
    (q 0 1 * q 2 0 - q 0 0 * q 2 1)^2 = _
  rw [det,hs 1 0,hs 2 1,hs 2 0]
  ring

theorem minor_11 (z : Q) :
    (g z).b 2 2 * (g z).b 0 0 - ((g z).b 2 0)^2 = ((g z).w)^2 * (g z).q 1 1 := by
  apply minor_transfer
  intro q hs
  change (q 0 0 * q 1 1 - q 0 1 * q 1 0) * (q 1 1 * q 2 2 - q 1 2 * q 2 1) -
    (q 0 1 * q 1 2 - q 0 2 * q 1 1)^2 = _
  rw [det,hs 1 0,hs 2 1,hs 2 0]
  ring

theorem axis_lower (i : I) (z : Q) (N f h : R) :
    Symbol.contract (axis_principal (g z) (i+1) f)
      (Symbol.A (g z) N (axis_principal (g z) (i+2) h)) =
      -4*N*f*h*region.read z (lower i) := by
  have hc : (g z).b (i+1) (i+1) * (g z).b (i+2) (i+2) - ((g z).b (i+1) (i+2))^2 =
      ((g z).w)^2 * (g z).q i i := by
    fin_cases i
    · exact minor_00 z
    · exact minor_11 z
    · exact minor_22 z
  rw [axis_contract,← neg_sub,hc,read_lower]
  calc
    _ = ((g z).v * (g z).w) * (-4*N*f*h*((g z).w*(g z).q i i)) := by ring
    _ = _ := by rw [(g z).volume,one_mul]

theorem axis_density_12 (z : Q) (N f h : R) :
    Symbol.contract (axis_principal (g z) 1 f) (Symbol.A (g z) N (axis_principal (g z) 2 h)) =
      -4*N*f*h*(g z).w*(g z).q 0 0 := by
  rw [mul_assoc _ (g z).w,← read_lower]
  exact axis_lower 0 z N f h

theorem axis_density_20 (z : Q) (N f h : R) :
    Symbol.contract (axis_principal (g z) 2 f) (Symbol.A (g z) N (axis_principal (g z) 0 h)) =
      -4*N*f*h*(g z).w*(g z).q 1 1 := by
  rw [mul_assoc _ (g z).w,← read_lower]
  exact axis_lower 1 z N f h

#print axioms minor_00
#print axioms minor_11
#print axioms axis_lower
#print axioms axis_density_12
#print axioms axis_density_20
end ADM.Quantum.Forced
