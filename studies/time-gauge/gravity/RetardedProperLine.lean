import RetardedProperZero
import HJQuadraticLimit

/-! # The interaction response on all smooth scalar lines -/
noncomputable section
namespace ADM.Quantum.Retarded
open TorusSpace Wheeler HJ Conformal
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000


open Filter
open scoped Topology

/-- The interaction part of the normalized response is itself an
admissible smooth scalar interaction. -/
def responseInteraction (u : Interaction) : Interaction :=
  let a := Interaction.const (3/16)
  let sq := Interaction.variableField.product Interaction.variableField
  let factor := (Interaction.const 1).plus (a.product sq)
  (Chern.nextInteraction (Chern.nextInteraction u)).plus
    (((Interaction.const (-1)).product a).product (factor.product u))

theorem response_val (u : Interaction) : (responseInteraction u).val = mass u := by
  change (Chern.nextInteraction u).slope + constR L (-1) * coeff *
    ((constR L 1 + coeff * (scalar * scalar)) * u.val) = _
  rw [mass,constR,constR,map_neg,map_one]
  ring

/-- Cubic term of the original scalar potential with its conformal correction. -/
def linearCoefficient (u : Interaction) : ℝ :=
  eval 0 (region.read (flat 0) (responseInteraction u).slope)

theorem linearCoefficient_eq (u : Interaction) :
    linearCoefficient u =
      eval 0 (region.read (flat 0) (Chern.nextInteraction (Chern.nextInteraction u)).slope) -
        3/16 * eval 0 (region.read (flat 0) u.slope) := by
  simp only [linearCoefficient,responseInteraction,Interaction.const,Interaction.plus,
    Interaction.product,Interaction.variableField,map_add,map_mul,map_zero,map_one,
    read_scalar,show phi (flat 0) = 0 from rfl,constR,AlgHom.commutes,map_neg]
  rw [show algebraMap ℝ ℝ (3/16) = 3/16 from rfl]
  ring

def integralLine (u : Interaction) (z : Q) (b : R) (t : ℝ) : ℝ :=
  avg (b * region.read (fixed z (t • phi z)) u.val)

theorem integralLine_zero (u : Interaction) (z : Q) (b : R) :
    integralLine u z b 0 = eval 0 (region.read (flat 0) u.val) * avg b := by
  rw [integralLine,zero_smul,read_interaction_zero u _ rfl,mul_comm b,constR,
    ← Algebra.smul_def,map_smul,smul_eq_mul]

private theorem fixed_move (z : Q) (t : ℝ) :
    ∀ᶠ r in 𝓝 t, fixed z (r • phi z) =
      region.move (fixed z (t • phi z)) (pack (0,phi z)) (r-t) := by
  have h : Tendsto (fun r : ℝ => r-t) (𝓝 t) (𝓝 0) := by
    simpa only [id_eq,sub_self] using (continuousAt_id (x := t)).sub_const t
  filter_upwards [h.eventually (move_line (fixed z (t • phi z)) (0,phi z) (fun _ _ => rfl))]
    with r hr
  apply Subtype.ext
  rw [hr]
  funext j
  rcases j with _ | ⟨i,j⟩
  · change r • phi z = t • phi z + (r-t) • phi z
    rw [_root_.sub_smul]
    abel
  · change (g z).q i j = (g z).q i j + (r-t) • (0:R)
    rw [smul_zero,add_zero]

theorem integralLine_derivative (u : Interaction) (z : Q) (b : R) (t : ℝ) :
    HasDerivAt (integralLine u z b)
      (integralLine (Chern.nextInteraction u) z (b*phi z) t) t := by
  let y := fixed z (t • phi z)
  let v := pack (0,phi z)
  let a := region.constant b * u.val
  have hd := (region.first_var y a v).comp_of_eq t
    ((hasDerivAt_id' t).sub_const t) (sub_self t).symm
  have e : pairing (region.mom y a) v = integralLine (Chern.nextInteraction u) z (b*phi z) t := by
    rw [← region.euler]
    dsimp only [a,v]
    rw [Region.velocity_mul,Region.velocity_const,zero_mul,zero_add,Region.read_const,
      u.field,velocity_scalar,project_pack _ (fun _ _ => rfl),unpack_pack]
    change avg (b * (region.read y u.slope * phi z)) = avg (b*phi z * region.read y u.slope)
    rw [mul_comm _ (phi z),mul_assoc]
  rw [mul_one,e] at hd
  apply hd.congr_of_eventuallyEq
  filter_upwards [fixed_move z t] with r hr
  change avg (b * region.read (fixed z (r • phi z)) u.val) =
    avg (region.read (region.move y v (r-t)) (region.constant b * u.val))
  rw [map_mul (region.read _),Region.read_const,hr]

theorem integralLine_taylor (u : Interaction) (z : Q) (b : R) :
    Tendsto (fun t => (integralLine u z b t - integralLine u z b 0 -
      t * integralLine (Chern.nextInteraction u) z (b*phi z) 0) / t^2)
      (𝓝[≠] 0)
      (𝓝 (integralLine (Chern.nextInteraction (Chern.nextInteraction u)) z
        (b*phi z*phi z) 0 / 2)) := by
  let d := integralLine (Chern.nextInteraction u) z (b*phi z)
  apply quadratic_limit (g := fun t => d t - d 0)
  · exact Eventually.of_forall fun t => by
      simpa only [one_mul] using ((integralLine_derivative u z b t).sub_const
        (integralLine u z b 0)).sub ((hasDerivAt_id' t).mul_const (d 0))
  · exact (integralLine_derivative (Chern.nextInteraction u) z (b*phi z) 0).sub_const (d 0)
  · simp
  · exact sub_self _

#print axioms response_val
#print axioms linearCoefficient_eq
#print axioms integralLine_derivative
#print axioms integralLine_taylor
end ADM.Quantum.Retarded
