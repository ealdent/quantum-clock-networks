import TorusUncertaintyPhase

/-! # Product spectral coordinates and their exact local modulation law -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Uncertainty
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace Real ENNReal
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Spectral.pull (A : Spectral H) (F : H ≃ₗᵢ[ℂ] H) : Spectral H where
  law ψ := A.law (F ψ)
  finite _ := A.finite _
  cut S := F.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((A.cut S).comp F.toContinuousLinearEquiv.toContinuousLinearMap)
  whole := by
    intro v
    change F.symm (A.cut univ (F v)) = v
    rw [A.whole,F.symm_apply_apply]
  mass := by
    intro S hs v
    change _ = ‖F.symm (A.cut S (F v))‖^2
    rw [F.symm.norm_map,A.mass _ hs]
  adj := by
    intro S hs v w
    change ⟪F.symm (A.cut S (F v)),w⟫_ℂ = ⟪v,F.symm (A.cut S (F w))⟫_ℂ
    rw [← F.inner_map_map (F.symm _) w,← F.inner_map_map v (F.symm _),
      F.apply_symm_apply,F.apply_symm_apply,A.adj _ hs]
  meet := by
    intro S T hs ht v
    change F.symm (A.cut S (F (F.symm (A.cut T (F v))))) = F.symm (A.cut (S ∩ T) (F v))
    rw [F.apply_symm_apply,A.meet _ _ hs ht]

theorem Spectral.pull_cut (A : Spectral H) (F : H ≃ₗᵢ[ℂ] H) (S : Set ℝ) (ψ : H) :
    (A.pull F).cut S ψ = F.symm (A.cut S (F ψ)) := rfl

namespace Standing
open ADM.Gowdy
open ADM.Gowdy.Weyl (H₂ Unitary₂ phase phase_norm W W_mul W₂ vacuum₂ ket₂ pair_ket₂
  fourier fourier_W)
open ADM.Gowdy.Position₂ (Config observe base)
open ADM.Gowdy.Physical (Sector Local)
open HJ.Flow.DeSitter hiding Sector
set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 4096
open Product (Word ket level after_level change change_apply)
open Position₂ (project paired observe_ket_ae)

private def cut {f : Config → ℝ} (hf : Measurable f) (S : Set ℝ) : Sector →L[ℂ] Sector := by
  classical
  exact if hs : MeasurableSet S then project (hf hs) else 0

private theorem cut_proj {f : Config → ℝ} (hf : Measurable f) {S : Set ℝ}
    (hs : MeasurableSet S) : cut hf S = project (hf hs) := by
  unfold cut
  exact dif_pos hs

def along {f : Config → ℝ} (hf : Measurable f) : Spectral Sector where
  law ψ := (Position.born (observe ψ)).map f
  finite ψ := by
    letI : IsFiniteMeasure (Position.born (observe ψ)) :=
      ⟨by rw [Position.born_univ]; exact ENNReal.ofReal_lt_top⟩
    infer_instance
  cut := cut hf
  whole ψ := by
    rw [cut_proj hf MeasurableSet.univ]
    exact Position₂.project_univ ψ
  mass := by
    intro S hs ψ
    rw [cut_proj hf hs,measureReal_def,Measure.map_apply hf hs,
      Position₂.project_probability (hf hs) ψ,ENNReal.toReal_ofReal (sq_nonneg _)]
  adj := by
    intro S hs ψ v
    rw [cut_proj hf hs]
    exact Position₂.project_inner _ _ _
  meet := by
    intro S T hs ht ψ
    rw [cut_proj hf hs,cut_proj hf ht,cut_proj hf (hs.inter ht)]
    exact Position₂.project_inter _ _ _

theorem along_cut {f : Config → ℝ} (hf : Measurable f) {S : Set ℝ} (hs : MeasurableSet S) :
    (along hf).cut S = project (hf hs) := cut_proj hf hs

def coordinate (i : ℕ) (a : ℝ) (z : Config) := a*(z i).1
theorem measurable_coord (i : ℕ) (a : ℝ) : Measurable (coordinate i a) :=
  measurable_const.mul (measurable_fst.comp (measurable_pi_apply i))

private theorem insert_phase (t : ℝ) (i : ℕ) (f : Word Position₂.h) :
    observe (Local i ⟨0,t,0,0⟩ (ket f)) =
      modulate (measurable_coord i t) (observe (ket f)) := by
  let g := change {i} (fun _ => W₂ ⟨0,t,0,0⟩) f
  let J := insert i (Finset.range (level f))
  have hi : i ∈ J := Finset.mem_insert_self _ _
  have hf (j : ℕ) (hj : j ∉ J) : f.val j = vacuum₂ :=
    after_level f j (le_of_not_gt (fun e => hj (Finset.mem_insert_of_mem (Finset.mem_range.mpr e))))
  have hg (j : ℕ) (hj : j ∉ J) : g.val j = vacuum₂ := by
    have hji : j ≠ i := by rintro rfl; exact hj hi
    simp [g,change_apply,hji,hf j hj]
  have hp : ∀ᵐ z ∂base, g.val i (z i) = phase (t*(z i).1) * f.val i (z i) := by
    have e : g.val i = W₂ ⟨0,t,0,0⟩ (f.val i) := by simp [g,change_apply]
    rw [e]
    exact paired.coordinate_ae i (paired.vacuum_ac.ae_le (pair_ae t (f.val i)))
  rw [Physical.Local,Product.site_ket]
  apply Lp.ext
  filter_upwards [observe_ket_ae g J hg,observe_ket_ae f J hf,
    modulate_ae (measurable_coord i t) (observe (ket f)),hp] with z h₁ h₂ h₃ h₄
  have e : (∏ j ∈ J.erase i, g.val j (z j) / vacuum₂ (z j)) =
      ∏ j ∈ J.erase i, f.val j (z j) / vacuum₂ (z j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [g,change_apply,(Finset.mem_erase.mp hj).1]
  change observe (ket g) z = _
  rw [h₁,h₃,h₂,← Finset.prod_erase_mul _ _ hi,← Finset.prod_erase_mul _ _ hi,e,h₄,
    coordinate]
  ring

theorem local_phase (i : ℕ) (t : ℝ) (ψ : Sector) :
    observe (Local i ⟨0,t,0,0⟩ ψ) = modulate (measurable_coord i t) (observe ψ) := by
  refine Product.induction (P:=fun v => observe (Local i ⟨0,t,0,0⟩ v) =
    modulate (measurable_coord i t) (observe v)) ψ
    (isClosed_eq (observe.continuous.comp (Local i _).continuous)
      ((modulate (measurable_coord i t)).continuous.comp observe.continuous))
    (insert_phase t i) (by simp) ?_ ?_
  · intro v w hv hw
    simp only [map_add,hv,hw]
  · intro c v hv
    simp only [map_smul,hv]

private theorem modulate_congr {f g : Config → ℝ} (hf : Measurable f) (hg : Measurable g)
    (e : f = g) : modulate (μ:=base) hf = modulate hg := by subst g; rfl

theorem characteristic (i : ℕ) (a t : ℝ) (ψ : Sector) :
    ⟪ψ,Local i ⟨0,t*a,0,0⟩ ψ⟫_ℂ = charFun ((along (measurable_coord i a)).law ψ) t := by
  rw [← observe.inner_map_map,local_phase]
  have e : coordinate i (t*a) = fun x => t * coordinate i a x := by
    funext x
    rw [coordinate,coordinate,mul_assoc]
  rw [modulate_congr _ (measurable_const.mul (measurable_coord i a) :
    Measurable (fun x => t*coordinate i a x)) e]
  exact modulate_char (measurable_coord i a) t (observe ψ)

#print axioms along
#print axioms local_phase
#print axioms characteristic
end Standing
end ADM.Quantum.TorusAtlas.Uncertainty
