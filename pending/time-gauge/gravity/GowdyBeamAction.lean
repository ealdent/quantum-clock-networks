import GowdyBeamChirality

/-! # Exact action of the ordered one-site quadratic expression on a displacement -/
noncomputable section
namespace ADM.Gowdy.Beam
open MeasureTheory Weyl Physical Renorm Product Filter UV Operator
open scoped InnerProductSpace ComplexConjugate Topology Interval
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 325000
set_option synthInstance.maxSize 2600
set_option maxRecDepth 3200


open Operator.Spectrum

def classical (F : Form) (z : Label) : ℝ := F.eval z.q z.p + F.eval z.r z.s

def linear (F : Form) (z : ℂ) := (F.mean:ℂ)*z + F.pair*conj z

def first : H₂ := ket₂ Packet.ground.raise.read Weyl.vacuum
def second : H₂ := ket₂ Weyl.vacuum Packet.ground.raise.read
def fluctuation (F : Form) (z : Label) :=
  linear F (fstZ z) • first + linear F (sndZ z) • second

theorem diagonal (F : Form) (q p : ℝ) :
    (F.eval q p:ℂ) = (F.mean:ℂ) * (conj (label q p) * label q p) +
      F.pair/2 * conj (label q p)^2 + conj F.pair/2*(label q p)^2 := by
  simp only [Form.eval,Form.pair,Form.mean,Complex.mk_eq_add_mul_I,label,map_add,map_mul,
    Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem plus_fst (v w : Label) : fstZ (Label.plus v w) = fstZ v + fstZ w := by
  simp [fstZ,Label.plus,label]
  ring

theorem plus_snd (v w : Label) : sndZ (Label.plus v w) = sndZ v + sndZ w := by
  simp [sndZ,Label.plus,label]
  ring

def symbol (F : Form) (c : ℝ) (v z : Label) :=
  (F.mean:ℂ) * (Operator.overlap v z + 2) + F.pair/2 * conj (quad v) +
    conj F.pair/2 * quad z - 2*c

theorem symbol_translate (F : Form) (c : ℝ) (w z : Label) :
    symbol F c (Label.plus z w) z = symbol F c w origin + classical F z +
      (linear F (fstZ z)*conj (fstZ w)+linear F (sndZ z)*conj (sndZ w)) := by
  have hf : fstZ origin = 0 := by simp [fstZ,origin,label]
  have hs : sndZ origin = 0 := by simp [sndZ,origin,label]
  simp only [symbol,classical,linear,Operator.overlap,quad,plus_fst,plus_snd,hf,hs,
    Complex.ofReal_add,diagonal F,map_add,map_pow]
  simp only [fstZ,sndZ]
  ring

theorem fluctuation_symbol (F : Form) (w z : Label) :
    ⟪coherent w,fluctuation F z⟫_ℂ =
      (linear F (fstZ z)*conj (fstZ w)+linear F (sndZ z)*conj (sndZ w)) *
        ⟪coherent w,vacuum₂⟫_ℂ := by
  simp only [fluctuation,first,second,inner_add_right,inner_smul_right,coherent,
    vacuum₂,inner_ket₂,←Packet.read_atom,Packet.adjoint,Packet.eigen,inner_smul_left,
    Packet.ground_read,fstZ,sndZ]
  ring

theorem translated_symbol (F : Form) (c : ℝ) (w z : Label) :
    ⟪W₂ z (coherent w),siteEnergy F c z⟫_ℂ =
      symbol F c (Label.plus z w) z * ⟪coherent w,vacuum₂⟫_ℂ := by
  have he : ⟪W₂ z (coherent w),coherent z⟫_ℂ = ⟪coherent w,vacuum₂⟫_ℂ := by
    rw [←W₂_vacuum z,LinearIsometryEquiv.inner_map_map]
  rw [←he,W₂_coherent,inner_smul_left,inner_smul_left,siteEnergy_symbol,symbol]
  ring

theorem site_action (F : Form) (c : ℝ) (z : Label) :
    siteEnergy F c z - W₂ z (siteEnergy F c origin) =
      (classical F z:ℂ) • coherent z + W₂ z (fluctuation F z) := by
  apply (W₂ z).symm.injective
  apply Circular.coherent_ext
  intro w
  rw [←inner_conj_symm,←inner_conj_symm _ (coherent w)]
  congr 1
  rw [← (W₂ z).inner_map_map,← (W₂ z).inner_map_map (coherent w) ((W₂ z).symm _),
    LinearIsometryEquiv.apply_symm_apply,LinearIsometryEquiv.apply_symm_apply,
    inner_sub_right,inner_add_right,inner_smul_right,translated_symbol,symbol_translate,
    LinearIsometryEquiv.inner_map_map,LinearIsometryEquiv.inner_map_map,
    ← W₂_vacuum z,LinearIsometryEquiv.inner_map_map,fluctuation_symbol]
  rw [siteEnergy_symbol,coherent_origin]
  unfold symbol
  ring

#print axioms diagonal
#print axioms symbol_translate
#print axioms site_action

end ADM.Gowdy.Beam
