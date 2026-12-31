import TorusCanonicalConventionSpace

/-! # Exact radiation-field conversion on the invariant finite-particle core -/

noncomputable section
namespace ADM.Slice.Tidal.Fock.Convention
open scoped Real Topology ComplexConjugate InnerProductSpace Classical
open ADM.Quantum.TensorForm (Forward forward_iff forward_ne)
open ADM.Quantum.AntiWick (basis)
open ADM.Slice.WaveSharp (Momentum phase phase_add phase_norm phase_neg)
open ADM.Slice.WaveSharp.Particles (rot rot_apply rot_add rot_zero turn)
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 3100
set_option maxHeartbeats 1000000

open ADM.Slice.WaveSharp.Particles (raise lower raise_turn lower_turn field_turn)

private def onCore : Core →ₗᵢ[ℂ] Core where
  toFun x := ⟨V (embed x),(turn turns (vector x)).property⟩
  map_add' x y := embed.injective (map_add V (embed x) (embed y))
  map_smul' c x := embed.injective (map_smul V c (embed x))
  norm_map' x := V.norm_map (embed x)

/-- Both signs of the rephasing preserve the core, with no support
condition on the occupied modes beyond the particle count. -/
def VCore : Core ≃ₗᵢ[ℂ] Core :=
  LinearIsometryEquiv.ofSurjective onCore (by
    intro x
    refine ⟨⟨⟨rot (-turns) (incl (embed x)),rotation_mem _ (embed x).property⟩,
      (turn (-turns) (vector x)).property⟩,?_⟩
    apply embed.injective
    apply incl.injective
    change rot turns (rot (-turns) (incl (embed x))) = incl (embed x)
    rw [← rot_add,add_neg_cancel,rot_zero])

theorem VCore_embed (x : Core) : embed (VCore x) = V (embed x) := rfl

theorem VCore_vector (x : Core) : vector (VCore x) = turn turns (vector x) := rfl

theorem VCore_ground : VCore ground = ground :=
  embed.injective V_ground

theorem V_raise (i : WaveMode) (x : Core) :
    rot turns (j (raise (encode i) (vector x))) =
      factor i.2 • j (raise (encode i) (vector (VCore x))) := by
  rw [VCore_vector,raise_turn turns_cons,decode_encode,factor_label]

theorem V_lower (i : WaveMode) (x : Core) :
    rot turns (j (lower (encode i) (vector x))) =
      conj (factor i.2) • j (lower (encode i) (vector (VCore x))) := by
  rw [VCore_vector,lower_turn turns_cons,decode_encode,factor_label]

variable {a : Mode → ℂ} (ha : Summable (fun k => ‖a k‖^2)) (h0 : ∀ j, a (0,j) = 0)

theorem V_radiation (x : Core) :
    VCore (radiation a ha h0 x) =
      radiation (packet a) (packet_sum ha) (packet_zero h0) (VCore x) := by
  apply vector_inj
  rw [VCore_vector,radiation_apply,radiation_apply,VCore_vector]
  apply j.injective
  exact field_turn turns_cons (reindex_sum ha) (reindex_sum (packet_sum ha)) (fun _ => rfl)
    (vector x)

theorem V_field (x : Core) :
    V (embed (radiation a ha h0 x)) =
      embed (radiation (packet a) (packet_sum ha) (packet_zero h0) (VCore x)) := by
  rw [← VCore_embed,V_radiation]

#print axioms VCore_ground
#print axioms V_raise
#print axioms V_lower
#print axioms V_radiation
#print axioms V_field

end ADM.Slice.Tidal.Fock.Convention
