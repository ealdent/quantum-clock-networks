import GowdyOperatorLimit

/-!
# A projected displacement detects the diagonal high-frequency energy
-/
noncomputable section
namespace ADM.Gowdy.Operator
open MeasureTheory Weyl Physical Product Renorm Packet
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1240000
set_option synthInstance.maxHeartbeats 240000

def gauss : ℂ := (Real.exp (-(1:ℝ)/4):ℂ)

theorem gauss_ne : gauss ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem ground_shift : ⟪ground.read,(atom 1 0).read⟫_ℂ = gauss := by
  rw [ground_read,read_atom,vacuum_coefficient]
  norm_num [gauss]

theorem twice_shift : ⟪ground.raise.raise.read,(atom 1 0).read⟫_ℂ = gauss := by
  rw [←adjoint',←adjoint',eigen₂,inner_smul_right,ground_shift]
  simp [label]

theorem two_shift : ⟪two,W 1 0 Weyl.vacuum⟫_ℂ = gauss/2 := by
  rw [two,←read_atom,inner_smul_left,twice_shift,map_div₀,map_ofNat,map_one]
  ring

theorem energy_shift (F : Form) :
    ⟪two,Packet.energy F (.atom 1 0)⟫_ℂ =
      (5 * (F.mean:ℂ) / 2 + 2 * F.pair + conj F.pair/4) * gauss := by
  have h₁ : ⟪ground.raise.raise.read,(atom 1 0).lower.raise.read⟫_ℂ = 4 * gauss := by
    rw [Packet.adjoint,lift₂,inner_smul_left,adjoint',twice_shift,map_ofNat]
  have h₂ : ⟪ground.raise.raise.read,(atom 1 0).raise.raise.read⟫_ℂ = 8 * gauss := by
    rw [Packet.adjoint,lift₂,inner_smul_left,Packet.adjoint,lift₁,inner_smul_left,ground_shift,
      map_ofNat,map_ofNat]
    ring
  have h₃ : (atom 1 0).lower.lower.read = (atom 1 0).read := by simp [eigen₂,label]
  rw [two,inner_smul_left,energy_normal,h₃]
  simp only [inner_add_right,inner_smul_right,h₁,h₂,twice_shift,map_div₀,map_one,map_ofNat]
  ring

def radial : H₂ := (1/2:ℂ) • pairedTwo

theorem radial_overlap : ⟪radial,coherent displaced⟫_ℂ = gauss/4 := by
  have h : ⟪radial,vacuum₂⟫_ℂ = 0 := by
    rw [radial,inner_smul_left,←inner_conj_symm,pairedTwo_orthogonal,map_zero,mul_zero]
  have e := center_signal
  change ⟪radial,centered⟫_ℂ = gauss/4 at e
  rw [centered,inner_sub_right,inner_smul_right,h,mul_zero,sub_zero] at e
  exact e

def offset (F : Form) := (F.mean:ℂ) + 2 * F.pair + conj F.pair/8

theorem radial_site (F : Form) (c : ℝ) :
    ⟪radial,siteEnergy F c displaced⟫_ℂ =
      tracePart F c * (gauss/4) + offset F * gauss := by
  have hv : ⟪Weyl.vacuum,Weyl.vacuum⟫_ℂ = 1 := ground_read ▸ ground_norm
  have he : ⟪Weyl.vacuum,W 1 0 Weyl.vacuum⟫_ℂ = gauss := by
    rw [←read_atom,←ground_read]
    exact ground_shift
  have ht : ⟪two,Weyl.vacuum⟫_ℂ = 0 := by
    rw [←inner_conj_symm,two_orthogonal,map_zero]
  rw [siteEnergy,inner_sub_right,inner_smul_right,radial_overlap,radial,inner_smul_left,
    pairedTwo,displaced]
  change conj (1/2:ℂ) * ⟪ket₂ two Weyl.vacuum + ket₂ Weyl.vacuum two,
    ket₂ (Packet.energy F (atom 1 0)) (W 0 0 Weyl.vacuum) +
      ket₂ (W 1 0 Weyl.vacuum) (Packet.energy F ground)⟫_ℂ - _ = _
  rw [energy_ground,W_zero]
  simp only [inner_add_right,inner_add_left,inner_ket₂,inner_smul_right,energy_shift,hv,
    he,ht,two_shift,two_norm,two_orthogonal,map_div₀,map_one,map_ofNat,tracePart,offset,
    Complex.ofReal_sub]
  ring

def source (i : ℕ) := replace rest i

theorem source_away (i j : ℕ) (hne : j ≠ i) : (source i).val j = origin := by
  simp [source,replace,rest,hne]

theorem source_pack (i : ℕ) : pack (source i) =
    fill (reference Position₂.h) i (coherent displaced) := by
  apply Subtype.ext
  funext j
  by_cases h : j = i
  · simp [pack,source,replace,fill,h]
  · simp only [fill,if_neg h]
    exact vacant _ j (source_away i j h)

theorem excite_ket (i : ℕ) : excitation i = ket (fill (reference Position₂.h) i radial) := by
  rw [excitation,burst,pack_rest,radial,←slot_apply,map_smul]

theorem excitation_source (i : ℕ) : ⟪excitation i,gen (source i)⟫_ℂ = gauss/4 := by
  have h : fill (reference Position₂.h) i Position₂.h.val = reference Position₂.h :=
    fill_self _ _
  rw [excite_ket,gen,source_pack,inner_fill,h,radial_overlap,inner_self_eq_norm_sq_to_K,
    reference_norm]
  simp

theorem source_local (F : Form) (c : ℝ) (i : ℕ) :
    ⟪excitation i,localAct F c (source i) i⟫_ℂ =
      tracePart F c * (gauss/4) + offset F * gauss := by
  have h : fill (reference Position₂.h) i Position₂.h.val = reference Position₂.h :=
    fill_self _ _
  have e (u v : H₂) :
      fill (fill (reference Position₂.h) i u) i v = fill (reference Position₂.h) i v := by
    apply Subtype.ext
    funext j
    by_cases hj : j = i <;> simp [fill,hj]
  have hs : (source i).val i = displaced := by simp [source,replace]
  rw [excite_ket,localAct,slot_apply,source_pack,e,inner_fill,h,hs,radial_site,
    inner_self_eq_norm_sq_to_K,reference_norm]
  simp

#print axioms energy_shift
#print axioms radial_overlap
#print axioms radial_site
#print axioms source_pack
#print axioms excitation_source
#print axioms source_local
end ADM.Gowdy.Operator
