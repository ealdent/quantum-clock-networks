import SliceHardyLeak
import SliceCell
import GowdyWeylGaussian

/-! # Translation rigidity for measurable clock symbols -/
noncomputable section
namespace ADM.Slice.BinaryCell
open Set MeasureTheory Filter Pair Shift Hardy
open scoped Topology InnerProductSpace InnerProduct
set_option synthInstance.maxHeartbeats 310000
set_option synthInstance.maxSize 3600
set_option maxHeartbeats 1350000

variable {A : Op H} {f : ℝ → ℂ}

/-- Each shift may have its own exceptional null set. Interchange the two
variables before choosing a base point. -/
theorem rigid (hf : Measurable f)
    (h : ∀ s : ℝ, ∀ᵐ r ∂volume, f (r+s) = f r) :
    ∃ c : ℂ, ∀ᵐ r ∂volume, f r = c := by
  have hm : MeasurableSet {p : ℝ × ℝ | f (p.2+p.1) = f p.2} :=
    measurableSet_eq_fun (hf.comp (measurable_snd.add measurable_fst)) (hf.comp measurable_snd)
  have he : ∀ᵐ r ∂volume, ∀ᵐ s ∂volume, f (r+s) = f r :=
    (Measure.ae_ae_comm (p := fun s r => f (r+s) = f r) hm).mp (ae_of_all _ h)
  obtain ⟨r,hr⟩ := he.exists
  refine ⟨f r,?_⟩
  filter_upwards [(measurePreserving_sub_right volume r).quasiMeasurePreserving.ae hr]
    with t ht
  rwa [add_sub_cancel] at ht

/-- The translated full-space observable. -/
def move (A : Op H) (s : ℝ) : Op H := unitary (-s) * A * unitary s

theorem move_ae (h : ∀ ψ : H, ⇑(A ψ) =ᵐ[volume] fun r => f r * ψ r)
    (s : ℝ) (ψ : H) :
    ⇑(move A s ψ) =ᵐ[volume] fun r => f (r+s) * ψ r := by
  change ⇑(U (-s) (A (U s ψ))) =ᵐ[volume] _
  have hp := (measurePreserving_sub_right volume (-s)).quasiMeasurePreserving
  filter_upwards [U_ae (-s) (A (U s ψ)),hp.ae (h (U s ψ)),hp.ae (U_ae s ψ)]
    with r hu hm hv
  rw [hu,hm,hv,sub_neg_eq_add,add_sub_cancel_right]

theorem move_commute (h : ∀ ψ : H, ⇑(A ψ) =ᵐ[volume] fun r => f r * ψ r) (s : ℝ) :
    Commute A (move A s) := by
  apply ContinuousLinearMap.ext
  intro ψ
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply]
  apply Lp.ext
  filter_upwards [h (move A s ψ),h ψ,move_ae h s (A ψ),move_ae h s ψ]
    with r ha hb hc hd
  rw [ha,hd,hc,hb,mul_left_comm]

theorem move_self (ha : IsSelfAdjoint A) (s : ℝ) : IsSelfAdjoint (move A s) := by
  have hu (u : ℝ) : star (unitary u) = unitary (-u) := unitary_adjoint u
  rw [IsSelfAdjoint,move,star_mul,star_mul,hu,hu,show star A = A from ha,neg_neg,mul_assoc]

theorem move_orbit (ha : IsSelfAdjoint A) :
    Orbit Hardy.flow (compress embed A) (fun s => compress embed (move A s)) := by
  simpa only [move,sandwich] using Hardy.group.orbits (compress_selfAdjoint embed ha)

/-- Compression retains enough information to detect every nonconstant
measurable symbol under at least one translation. -/
theorem moves (hf : Measurable f)
    (h : ∀ ψ : H, ⇑(A ψ) =ᵐ[volume] fun r => f r * ψ r)
    (hn : ¬ ∃ c : ℂ, ∀ᵐ r ∂volume, f r = c) :
    ∃ s, compress embed (move A s) ≠ compress embed A := by
  by_contra! he
  apply hn
  apply rigid hf
  intro s
  have ha : move A s = A := (approx_compress (move_ae h s)).unique
    ((he s).symm ▸ approx_compress h)
  have hs := move_ae h s Gowdy.Weyl.vacuum
  rw [ha] at hs
  filter_upwards [hs,h Gowdy.Weyl.vacuum,Gowdy.Weyl.vacuum_ne] with r hr hz hv
  exact mul_right_cancel₀ hv (hr.symm.trans hz)

theorem leaks (hf : Measurable f) (ha : IsSelfAdjoint A)
    (h : ∀ ψ : H, ⇑(A ψ) =ᵐ[volume] fun r => f r * ψ r)
    (hn : ¬ ∃ c : ℂ, ∀ᵐ r ∂volume, f r = c) :
    0 < ‖intrinsic embed A‖ := by
  obtain ⟨_,hs⟩ := moves hf h hn
  exact mobile_leaks ha (move_self ha) (move_commute h) (move_orbit ha) hs

theorem noncentral (hf : Measurable f) (ha : IsSelfAdjoint A)
    (h : ∀ ψ : H, ⇑(A ψ) =ᵐ[volume] fun r => f r * ψ r)
    (hn : ¬ ∃ c : ℂ, ∀ᵐ r ∂volume, f r = c) :
    ∃ c : ℝ, 0 < c ∧ ∃ᶠ s in 𝓝[>] (0:ℝ),
      c * s ≤ ‖compress embed A * compress embed (move A s) -
        compress embed (move A s) * compress embed A‖ := by
  obtain ⟨_,hs⟩ := moves hf h hn
  exact mobile_noncentral (move_orbit ha) hs

#print axioms rigid
#print axioms moves
#print axioms leaks
#print axioms noncentral
end ADM.Slice.BinaryCell
