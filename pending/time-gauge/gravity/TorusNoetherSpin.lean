import TorusNoetherBilinear
import TorusClipCharge
import TorusResponseNoether
import TorusAtlasRates

/-! # Translation on a finite section and its uniform weakened bound -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Noether
open TorusSpace Filter Set Finset
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3000
set_option maxHeartbeats 1100000
open LatticeCharge (Site Data idx angular)
open LatticeAtlas (Sequence coefficient site envelope loss lighter envelope_pos)
open TensorForm (Index)
open TorusMetric
variable {s c : ℝ} {u : Atlas s c} {d v : State} {S : Finset Site}
  {γ : ℝ → State} {τ : ℝ}

open LatticeChart (rotationVelocity translationVelocity)
open TorusModuli (embed waves)
open TorusModuli.Response (sectionData section_derivative)
open LatticeAtlas (toSequence toSequence_at truncated lighter_apply loss_pos)

def turn (S : Finset Site) (j : I) (d : State) : State :=
  includeFinite S (embed (translationVelocity j (waves S (project S d))))

theorem finite_zero (hd : Ball s u.t d) (S : Finset Site) (j : I) :
    fderiv ℝ u.H (cutoff S d) (turn S j d) = 0 := by
  let x := waves S (project S d)
  let E := sectionData (S := S) d.2.1.1 d.2.2.1
  let L := (includeFinite S).comp embed
  let U := {y | Ball s u.t (includeFinite S (E y))}
  let H := u.H ∘ (fun y => includeFinite S (E y))
  have he : HasFDerivAt (fun y => includeFinite S (E y)) L x :=
    (includeFinite S).hasFDerivAt.comp x (section_derivative _ _ x)
  have hu : U ∈ 𝓝 x := he.continuousAt.preimage_mem_nhds (hd.truncate S).nhds
  have hh : HasFDerivAt H ((fderiv ℝ u.H (cutoff S d)).comp L) x :=
    (u.analytic_H (hd.truncate S)).differentiableAt.hasFDerivAt.comp x he
  have hi : ∀ᶠ w in 𝓝 (0 : Point), H (LatticeChart.action w x) = H x :=
    (LatticeChart.invariant_germ_of_neighborhood (H := H) hu
      (fun y hy w hw => Clip.translation (u := u) (e := E y)
        (f := E (LatticeChart.action w y)) w hy hw rfl)).self_of_nhds
  have hf := LatticeChart.translation_fderiv_zero hh.differentiableAt hi j
  rw [hh.fderiv] at hf
  exact hf

private theorem spin_bound (S : Finset Site) (j : I) (x : Sequence) :
    ‖lighter (toSequence S (rotationVelocity j (truncated S x)))‖ ≤ ‖x‖ := by
  apply (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr
  intro i
  rw [lighter_apply,toSequence_at]
  by_cases hi : site i ∈ S
  · let z := rotationVelocity j (truncated S x)
    rw [show LatticeChart.extend z i = z ⟨site i,hi⟩ i.2.2 from
      LatticeChart.extend_at z (site i) hi i.2.2]
    let w := if i.2.2 = 0 then -x (idx (site i) 1) else x (idx (site i) 0)
    have hw : ‖w‖ ≤ ‖x‖ := by
      unfold w
      split
      · rw [norm_neg]; exact x.norm_coe_le_norm _
      · exact x.norm_coe_le_norm _
    have eq : z ⟨site i,hi⟩ i.2.2 = envelope i * ((i.1.val j : ℝ) * w) := by
      have henv (b : Fin 2) : envelope (idx (site i) b) = envelope i := rfl
      simp only [z,rotationVelocity,truncated,coefficient,henv,w]
      change (i.1.val j : ℝ) * _ = _
      split <;> ring
    rw [eq,mul_div_cancel_left₀ _ (envelope_pos i).ne',norm_div,norm_mul,
      Real.norm_eq_abs (loss i),abs_of_pos (loss_pos i),div_le_iff₀ (loss_pos i),mul_comm ‖x‖]
    refine mul_le_mul ?_ hw (norm_nonneg _) (loss_pos i).le
    exact (LatticeAtlas.component_bound i j).trans
      (le_self_pow₀ (TensorForm.K_ge_one i) (by decide : 4 ≠ (0 : ℕ)))
  · simp [LatticeChart.extend,show (i.1,i.2.1) ∉ S from hi]

theorem turn_bound (S : Finset Site) (j : I) (d : State) :
    ‖weaken (turn S j d)‖ ≤ ‖d‖ := by
  let rot (x : Sequence) := lighter (toSequence S (rotationVelocity j (truncated S x)))
  change ‖((0 : ℝ),((0 : TorusModuli.Hom),rot d.2.1.2),
    ((0 : TorusModuli.Hom),rot d.2.2.2))‖ ≤ ‖d‖
  simp only [Prod.norm_def,norm_zero,max_le_iff]
  have hx := spin_bound S j d.2.1.2
  have hp := spin_bound S j d.2.2.2
  exact ⟨norm_nonneg d,⟨norm_nonneg d,hx.trans
    ((norm_snd_le _).trans ((norm_fst_le _).trans (norm_snd_le d)))⟩,
    norm_nonneg d,hp.trans
      ((norm_snd_le _).trans ((norm_snd_le _).trans (norm_snd_le d)))⟩

#print axioms finite_zero
#print axioms turn_bound

end ADM.Quantum.TorusAtlas.Noether
