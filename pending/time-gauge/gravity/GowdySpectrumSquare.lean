import GowdySpectrumFloor

/-!
# Exact completion of the square in the physical oscillator coordinates

The square uses the actual position and momentum operators on the common
packet domain. No change of vacuum and no mode cutoff enter the identity.
-/
noncomputable section
namespace ADM.Gowdy.Operator.Spectrum
open MeasureTheory Weyl Physical Renorm Product Filter
open scoped InnerProductSpace ComplexConjugate Topology
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 2048

variable {F : Form}

theorem ladder_identity (f : Packet) :
    f.raise.lower.read = f.lower.raise.read + (2:ℂ) • f.read := by
  rw [← Packet.read_scale,← Packet.read_add]
  apply Packet.read_eq.mpr
  funext x
  simp only [Packet.lower,Packet.raise,Packet.ψ,Packet.D]
  ring

theorem raise_gram (f g : Packet) :
    ⟪f.raise.read,g.raise.read⟫_ℂ =
      ⟪f.lower.read,g.lower.read⟫_ℂ + 2 * ⟪f.read,g.read⟫_ℂ := by
  rw [← Packet.adjoint' f g.raise,ladder_identity,inner_add_right,inner_smul_right,
    Packet.adjoint f g.lower]

theorem energy_gram (F : Form) (f g : Packet) :
    ⟪f.read,Packet.energy F g⟫_ℂ =
      F.mean * (⟪f.lower.read,g.lower.read⟫_ℂ + ⟪f.read,g.read⟫_ℂ) +
      F.pair / 2 * ⟪f.lower.read,g.raise.read⟫_ℂ +
      conj F.pair / 2 * ⟪f.raise.read,g.lower.read⟫_ℂ := by
  simp only [Packet.energy_normal,inner_add_right,inner_smul_right,
    Packet.adjoint f g.lower,Packet.adjoint f g.raise,Packet.adjoint' f g.lower]

def squeeze (F : Form) (f : Packet) : H :=
  (strength F:ℂ) • f.lower.read + F.pair • f.raise.read

theorem completed_square (h : Positive F) (f g : Packet) :
    2 * (strength F:ℂ) * (⟪f.read,Packet.energy F g⟫_ℂ -
      frequency F * ⟪f.read,g.read⟫_ℂ) = ⟪squeeze F f,squeeze F g⟫_ℂ := by
  have h₁ : (strength F:ℂ)^2 + (‖F.pair‖:ℂ)^2 = 2 * strength F * F.mean := by
    exact_mod_cast h.strength_sq
  have h₂ : ((F.mean:ℂ)-frequency F) * strength F = (‖F.pair‖:ℂ)^2 := by
    exact_mod_cast h.difference
  have h₃ : F.pair * conj F.pair = (‖F.pair‖:ℂ)^2 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow]
  simp only [energy_gram,squeeze,inner_add_left,inner_add_right,
    inner_smul_right,inner_smul_left,Complex.conj_ofReal,raise_gram]
  linear_combination -⟪f.lower.read,g.lower.read⟫_ℂ * h₁ +
    2 * ⟪f.read,g.read⟫_ℂ * h₂ -
    (⟪f.lower.read,g.lower.read⟫_ℂ + 2 * ⟪f.read,g.read⟫_ℂ) * h₃

def leftSquare (F : Form) (z : Label) : H₂ :=
  ket₂ (squeeze F (.atom z.q z.p)) (W z.r z.s vacuum)

def rightSquare (F : Form) (z : Label) : H₂ :=
  ket₂ (W z.q z.p vacuum) (squeeze F (.atom z.r z.s))

theorem site_square (h : Positive F) (c : ℝ) (w z : Label) :
    2 * (strength F:ℂ) * (⟪coherent w,siteEnergy F c z⟫_ℂ -
      2 * ((frequency F:ℂ) - c) * ⟪coherent w,coherent z⟫_ℂ) =
      ⟪leftSquare F w,leftSquare F z⟫_ℂ + ⟪rightSquare F w,rightSquare F z⟫_ℂ := by
  simp only [leftSquare,rightSquare,siteEnergy,coherent,inner_sub_right,inner_add_right,
    inner_smul_right,inner_ket₂,← Packet.read_atom,← completed_square h]
  ring

def leftAt (F : Form) (i : ℕ) (w : Modes) : Sector :=
  slot (pack w) i (leftSquare F (w.val i))

def rightAt (F : Form) (i : ℕ) (w : Modes) : Sector :=
  slot (pack w) i (rightSquare F (w.val i))

theorem local_square (h : Positive F) (c : ℝ) (i : ℕ) (w z : Modes) :
    2 * (strength F:ℂ) * (⟪gen w,localAct F c z i⟫_ℂ -
      2 * ((frequency F:ℂ) - c) * ⟪gen w,gen z⟫_ℂ) =
      ⟪leftAt F i w,leftAt F i z⟫_ℂ + ⟪rightAt F i w,rightAt F i z⟫_ℂ := by
  have he := inner_fill_right (pack w) (pack z) i ((pack z).val i)
  rw [fill_self] at he
  rw [gen,gen,localAct,leftAt,leftAt,rightAt,rightAt,slot_apply,slot_apply,
    slot_apply,slot_apply,slot_apply,inner_fill_right,
    inner_fill _ _ _ (leftSquare _ _) _,inner_fill _ _ _ (rightSquare _ _) _,he,← mul_add,
    ← site_square h c (w.val i) (z.val i)]
  change 2 * (strength F:ℂ) * (_ * ⟪coherent (w.val i),siteEnergy F c (z.val i)⟫_ℂ -
    _ * (_ * ⟪coherent (w.val i),coherent (z.val i)⟫_ℂ)) = _
  ring

#print axioms completed_square
#print axioms site_square
#print axioms local_square
end ADM.Gowdy.Operator.Spectrum
