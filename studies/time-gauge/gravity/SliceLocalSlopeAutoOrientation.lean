import SliceLocalSlopeAuto

/-! # Opposite orientations are detected by a single lapse pulse -/
noncomputable section
namespace ADM.Slice.Local.Slope
open Pair Filter
open LocalWeight (Dom Fixed oneGen pulseGen one_congr)
open Sample.Binary (weights site probe inclined inclined_jet inclined_good inclined_origin
  response pulse_slope coord)
open scoped Topology ContDiff
set_option synthInstance.maxHeartbeats 350000
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 1600000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {F : Bool → Frame} {i₀ : Bool} {R A : Surface} {h : ℝ} {Q B : Jet → Op E}
  {k : Fin 3} {K L : Module.End ℂ (Dom F i₀ E)}
  {m : V →L[ℝ] ℝ} {v : E} {Φ Ψ : Dom F i₀ E}
open Sample.Binary (lower up_lower ratio)
variable {z : Jet} {f g : Frame}

/-- For a common ambient metric the only distinct unit normals are opposites. -/
theorem opposite (hf : z ∈ f.dom) (hg : z ∈ g.dom)
    (he : f.g z.1 = g.g z.1) (hd : f.n z ≠ g.n z) : g.n z = -f.n z := by
  obtain ⟨r,u,hu⟩ := f.split hf (g.n z)
  have h0 : u = 0 := by
    by_contra hne
    have ho := g.orth z hg u
    rw [← he,hu,map_add,map_smul,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,f.orth z hf,smul_zero,zero_add] at ho
    exact (f.pos z hf u hne).ne' ho
  rw [h0,map_zero,add_zero] at hu
  have heq := g.unit z hg
  rw [← he,hu,map_smul,map_smul,ContinuousLinearMap.smul_apply,f.unit z hf,
    smul_eq_mul,smul_eq_mul] at heq
  have hr : (r-1)*(r+1) = 0 := by linarith
  rcases mul_eq_zero.mp hr with h|h
  · rw [sub_eq_zero.mp h,one_smul] at hu
    exact absurd hu.symm hd
  · rw [hu,show r = -1 by linarith,neg_one_smul]

theorem opposite_response (hf : z ∈ f.dom) (hg : z ∈ g.dom)
    (he : f.g z.1 = g.g z.1) (hd : f.n z ≠ g.n z) (l : Cov) :
    response f g z l = (4:ℝ) • f.up z l := by
  have hn := opposite hf hg he hd
  have hu : g.up z l = f.up z l := by
    have ht : lower g z (f.up z l) = l := by
      ext u
      change g.g z.1 (z.2 (f.up z l)) (z.2 u) = l u
      rw [← he,f.raise z hf]
    exact (congrArg (g.up z) ht.symm).trans (up_lower hg _)
  have hr : ratio f g z = -1 := by rw [ratio,hn,map_neg,f.unit z hf,neg_neg]
  have hr' : ratio g f z = -1 := by
    rw [ratio,← he,hn,map_neg,ContinuousLinearMap.neg_apply,f.unit z hf,neg_neg]
  rw [response,hr,hr',hu,← add_smul]
  norm_num

/-- Every coordinate pulse has a reading with angular factor exactly four. -/
theorem opposite_read (hf : z ∈ f.dom) (hg : z ∈ g.dom)
    (he : f.g z.1 = g.g z.1) (hd : f.n z ≠ g.n z) (k : Fin 3) :
    ∃ m : V →L[ℝ] ℝ, m (f.n z) = m (g.n z) ∧ m (z.2 (response f g z (coord k))) = 4 := by
  let a := TorusSpace.axis k
  refine ⟨f.g z.1 (z.2 a),?_,?_⟩
  · rw [f.sym z hf _ (f.n z),f.orth z hf,he,g.sym z hg _ (g.n z),g.orth z hg]
  · rw [opposite_response hf hg he hd,map_smul,map_smul,f.sym z hf _ (z.2 (f.up z _)),
      f.raise z hf]
    simp [coord,a,TorusSpace.axis]

/-- A single test pair, at the jet itself, suffices in the orientation case. -/
theorem Acts.projective_opposite (ha : Acts F i₀ h Q B k K L)
    (hz : z ∈ Multi.common F) (he : (F false).g z.1 = (F true).g z.1)
    (hd : (F false).n z ≠ (F true).n z) (hh : h ≠ 0)
    (hexact : Exact F i₀ h Q k K L) :
    Q z * Q z = Q z := by
  by_contra hn
  obtain ⟨v,hv⟩ := Sample.Binary.unsharp_vector (Q z) (sub_ne_zero.mpr (Ne.symm hn))
  obtain ⟨m,hm,hm'⟩ := opposite_read (hz false) (hz true) he hd k
  let A := inclined z
  have hA : Good (Multi.chart F i₀) site A := inclined_good (f:=Multi.chart F i₀) hz
  have hj : jet A 0 = z := inclined_origin _
  have hmA : m ((F false).n (jet A 0)) = m ((F true).n (jet A 0)) := by rw [hj]; exact hm
  have hq : ContinuousAt (fun N : J => Q (A 0,N) v) (jet A 0).2 := by
    rw [hj,show A 0 = z.1 from congrArg Prod.fst hj]
    exact (ha.smooth_weight hz (.inr hd) hh v).continuousAt.comp
      (f:=fun N : J => (z.1,N)) (continuousAt_const.prodMk_nhds continuousAt_id)
  have hf := ha.freeze_vector hA hmA v hq
  have heq := hexact A hA m v
  dsimp only at hf heq
  rw [hf,hj] at heq
  have ht := Multi.anomaly_probe F i₀ h (Q z) hA (x:=0) (by simp [site])
    (regular_pulse site (k,false)) m v
  rw [Multi.anomaly,LinearMap.sub_apply,Submodule.coe_sub,Pi.sub_apply,pulse_slope,hj,hm'] at ht
  have hez := (sub_eq_zero.mpr heq).symm.trans ht
  exact neg_ne_zero.mpr (smul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hh))
    (smul_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num)) hv)) hez.symm

#print axioms opposite
#print axioms opposite_response
#print axioms opposite_read
#print axioms Acts.projective_opposite
end ADM.Slice.Local.Slope
