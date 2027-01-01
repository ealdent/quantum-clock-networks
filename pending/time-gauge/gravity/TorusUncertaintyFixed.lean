import TorusUncertaintyTail

/-! # A fixed normal preparation has vanishing disk probabilities on the far tail -/
noncomputable section
namespace ADM.Quantum.TorusAtlas.Uncertainty
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace Real ENNReal
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 200000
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

variable (e : Torus.Catalog)
variable {a b w : ℕ → ℝ}

theorem position_vanish (ha : ∀ i, a i ≠ 0) (hw : Tendsto (fun i => w i / a i) atTop (𝓝 0))
    (ψ : Torus.fixed e) :
    Tendsto (fun i => ‖(positionSquare e i (a i)).cut (Iic ((w i)^2)) ψ‖) atTop (𝓝 0) := by
  refine (site_vanish ha hw (tendsto_const_nhds (x:=ψ.val))).congr' ?_
  filter_upwards with i
  change _ = ‖((positionSquare e i (a i)).cut (Iic ((w i)^2)) ψ).val‖
  rw [positionSquare,Spectral.restrict_val _ _ _ measurableSet_Iic,
    along_cut _ measurableSet_Iic]
  rfl

theorem momentum_vanish (hb : ∀ i, b i ≠ 0) (hw : Tendsto (fun i => w i / b i) atTop (𝓝 0))
    (ψ : Torus.fixed e) :
    Tendsto (fun i => ‖(momentumSquare e i (b i)).cut (Iic ((w i)^2)) ψ‖) atTop (𝓝 0) := by
  refine (site_vanish hb hw (transform_limit ψ.val)).congr' ?_
  filter_upwards with i
  rw [momentumSquare,Spectral.pull_cut,LinearIsometryEquiv.norm_map]
  change _ = ‖((positionSquare e i (b i)).cut (Iic ((w i)^2)) (neutralFourier e i ψ)).val‖
  rw [positionSquare,Spectral.restrict_val _ _ _ measurableSet_Iic,along_cut _ measurableSet_Iic]
  rfl

theorem mixed_vanish {ι : Type*} (v : ι → Torus.fixed e)
    (hv : HasSum (fun k => ‖v k‖^2) 1) (Q : ℕ → Spectral (Torus.fixed e))
    (hq : ∀ ψ, Tendsto (fun i => ‖(Q i).cut (Iic ((w i)^2)) ψ‖) atTop (𝓝 0)) :
    Tendsto (fun i => (Expectation.mixed v hv).read ((Q i).cut (Iic ((w i)^2)))) atTop (𝓝 0) := by
  let f (i : ℕ) (k : ι) := ((Q i).law (v k)).real (Iic ((w i)^2))
  have hf (i : ℕ) (k : ι) : f i k ≤ ‖v k‖^2 := by
    unfold f
    rw [← (Q i).total (v k)]
    exact measureReal_mono (subset_univ _)
  have hs (i : ℕ) : Summable (f i) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) (hf i) hv.summable
  simp only [Expectation.mixed_law _ _ _ measurableSet_Iic]
  change Tendsto (fun i => ∑' k, f i k) atTop (𝓝 0)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨T,hT⟩ := (hv.eventually (lt_mem_nhds (show 1 - ε < 1 by linarith))).exists
  have hT' : Tendsto (fun i => ∑ k ∈ T, (‖v k‖^2 - f i k)) atTop (𝓝 (∑ k ∈ T, ‖v k‖^2)) := by
    refine tendsto_finset_sum _ fun k _ => ?_
    simpa only [f,Spectral.mass _ _ measurableSet_Iic,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
      using ((hq (v k)).pow 2).const_sub (‖v k‖^2)
  filter_upwards [hT'.eventually (lt_mem_nhds hT)] with i hi
  have hu := (hv.summable.sub (hs i)).sum_le_tsum T
    (fun k _ => sub_nonneg.mpr (hf i k))
  rw [hv.summable.tsum_sub (hs i),hv.tsum_eq] at hu
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (tsum_nonneg (fun k => show 0 ≤ f i k from measureReal_nonneg))]
  simpa only [sub_sub_cancel] using sub_lt_comm.mp (hi.trans_le hu)

theorem fixed_score {ι : Type*} (v : ι → Torus.fixed e)
    (hv : HasSum (fun k => ‖v k‖^2) 1) {h t : ℝ} (hh : h ≠ 0)
    (hab : ∀ i, a i * b i = h)
    (ha : Tendsto (fun i => disk e t i / a i) atTop (𝓝 0))
    (hb : Tendsto (fun i => disk e t i / b i) atTop (𝓝 0)) :
    Tendsto (fun i => neutralScore e (Expectation.mixed v hv) (a i) (b i) t i)
      atTop (𝓝 0) := by
  have hn (i : ℕ) : a i * b i ≠ 0 := (hab i).trans_ne hh
  have hq := mixed_vanish e v hv (fun i => positionSquare e i (a i))
    (position_vanish e (fun i => left_ne_zero_of_mul (hn i)) ha)
  have hp := mixed_vanish e v hv (fun i => momentumSquare e i (b i))
    (momentum_vanish e (fun i => right_ne_zero_of_mul (hn i)) hb)
  simpa only [zero_add] using hq.add hp

theorem dominated_zero (Q : ℕ → Spectral (Torus.fixed e))
    (hq : ∀ ψ, Tendsto (fun i => ‖(Q i).cut (Iic ((w i)^2)) ψ‖) atTop (𝓝 0))
    (A : Torus.fixed e →L[ℂ] Torus.fixed e)
    (hd : ∀ i ψ, ‖A ψ‖ ≤ ‖(Q i).cut (Iic ((w i)^2)) ψ‖) : A = 0 := by
  apply ContinuousLinearMap.ext
  intro ψ
  exact norm_le_zero_iff.mp (ge_of_tendsto (hq ψ) (Eventually.of_forall (fun i => hd i ψ)))

#print axioms position_vanish
#print axioms momentum_vanish
#print axioms mixed_vanish
#print axioms fixed_score
#print axioms dominated_zero
end Standing
end ADM.Quantum.TorusAtlas.Uncertainty
