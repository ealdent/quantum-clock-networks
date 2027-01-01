import SliceKickPacket
import TorusSharpLadderCoeff
import TorusShearPacket
import TorusMotionLaunch

/-! # The entire neutral coherent kick realizes the exact Einstein initial label -/
noncomputable section
namespace ADM.Slice.Kick
open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open Quantum Quantum.Sharp
open ADM.Gowdy.Weyl (phase phase_norm phase_add phase_cont)
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 1200000

open AntiWick.Infinite (End neutral vacuum)
open Motion.Readout (meter detector hermitian contraction)
variable {a h r p : ℝ} {j : Fin 5} {ρ : TorusQuantum.Width}

open AntiWick (Fock basis basis_left coherent_norm)
open AntiWick.Infinite (Space embed)
open AntiWick.Infinite.Packet
open LatticeCharge (Site)

theorem seat_source (S : Finset Site) (j : Fin 5) (z : ℂ) (h : ℝ) :
    (seat j (vector (Shear.amplitude z h))).val = source (Shear.label j z ∘ embed S) h := by
  let J := neutral.subtypeL.comp (seat j).toContinuousLinearMap
  let y := source (Shear.label j z ∘ embed S) h
  let v := vector (Shear.amplitude z h)
  have he : ContinuousLinearMap.adjoint J y = v := by
    apply lp.ext
    funext μ
    obtain ⟨n,rfl⟩ : ∃ n, μ = Multiset.replicate n () :=
      ⟨μ.card,Multiset.eq_replicate_card.mpr (fun _ _ => Subsingleton.elim _ _)⟩
    rw [← basis_left,ContinuousLinearMap.adjoint_inner_right]
    change ⟪(seat j (basis Unit (Multiset.replicate n ()))).val,y⟫_ℂ = _
    rw [seat_basis,basis_left,Multiset.map_replicate,← basis_left (Multiset.replicate n ()) v]
    change source (Shear.label j z ∘ embed S) h (Shear.occ j n) =
      ⟪number n,vector (Shear.amplitude z h)⟫_ℂ
    rw [Shear.source_entry,← inner_conj_symm,vector_number,Shear.mean,map_mul,map_div₀,
      map_pow,Complex.conj_ofReal,Complex.conj_ofReal,starRingEnd_self_apply]
  have hv : ‖v‖ = 1 := coherent_norm _
  have hs : ⟪J v,y⟫_ℂ = 1 := by
    rw [← ContinuousLinearMap.adjoint_inner_right,he,inner_self_eq_norm_sq_to_K,hv]
    norm_num
  have hn : ‖J v‖ = 1 := (seat j).norm_map v |>.trans hv
  have hy : ‖y‖ = 1 := source_unit _ _
  change J v = y
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq (𝕜:=ℂ),hs,hn,hy]
  norm_num

theorem seat_localized (j : Fin 5) (z : ℂ) :
    Localized (Shear.label j z) (fun h => seat j (vector (Shear.amplitude z h))) := by
  apply Shear.localized_of_close
  · intro h _
    rw [LinearIsometry.norm_map,vector,coherent_norm]
  · intro S
    simp only [seat_source S,sub_self,norm_zero]
    exact tendsto_const_nhds

variable {s c T ε : ℝ} {u : TorusAtlas.Atlas s c} {γ : ℝ → TorusAtlas.State}

def start (ρ : TorusQuantum.Width) (p : ℝ) : ℂ :=
  (↑(p / (Real.sqrt 2 * ρ.val)) : ℂ) * Complex.I

theorem packet_start (ρ : TorusQuantum.Width) (j : Fin 5) (h p : ℝ) :
    packet ρ j h p = seat j (vector (Shear.amplitude (start ρ p) h)) := by
  rw [packet_eq,Shear.amplitude,start,Complex.real_smul,frequency]
  congr 2
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem label_start (q : Motion.Launch u a j p T ε γ) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) :
    Motion.label β ρ γ 0 = Shear.label j (start ρ p) := by
  funext i
  rcases i with g|⟨i,k⟩
  · rw [Motion.label,AntiWick.Infinite.Packet.Chart.canonical_eq,q.clock.initial,
      TorusAtlas.Homogeneous.datum_eq]
    by_cases he : g = j
    · subst g
      apply Complex.ext <;> simp [Shear.label,start,TorusAtlas.Clip.encode,
        AntiWick.Infinite.Packet.Chart.unitFrame,-Complex.ofReal_div]
    · have hn : (Sum.inl g : AntiWick.Infinite.AllMode) ≠ Sum.inl j := by simpa
      apply Complex.ext <;> simp [Shear.label,Pi.single_eq_of_ne hn,
        TorusAtlas.Clip.encode,Pi.single_eq_of_ne he]
  · rw [q.segment.no_wave β ρ (by simpa using q.duration.le)]
    simp [Shear.label]

theorem localized (q : Motion.Launch u a j p T ε γ) (β : ScaleTT.Frame)
    (ρ : TorusQuantum.Width) :
    Localized (Motion.label β ρ γ 0) (fun h => packet ρ j h p) := by
  simp_rw [label_start q β ρ,packet_start]
  exact seat_localized j _

#print axioms seat_source
#print axioms localized
end ADM.Slice.Kick
