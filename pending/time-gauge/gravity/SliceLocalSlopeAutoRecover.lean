import SliceLocalSlopeAutoBend

/-! # The spatial jet of a normal detects both metric and orientation -/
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
variable {z : Jet}
namespace Auto
variable {f g : Frame} {a : Sensor}
open Sample.Binary (lower up_lower)

/-- Comparing a bent surface with a flat one removes the change arising from
moving the spacetime event. The remaining normal derivative is exactly the
inverse induced metric. -/
theorem recover (hf : z ∈ f.dom) (hg : z ∈ g.dom)
    (he : ∀ l, normalJet f (bend l (f.n z) z) = normalJet g (bend l (f.n z) z)) :
    f.g z.1 = g.g z.1 ∧ f.n z = g.n z := by
  simp only [normalJet_bend hf,normalJet_bend hg,Prod.mk.injEq] at he
  have hn := (he 0).1
  refine ⟨?_,hn⟩
  have hd (l : Cov) (u : X) :
      fderiv ℝ f.n z (z.2 u,l u • l.smulRight (f.n z)) =
      fderiv ℝ g.n z (z.2 u,l u • l.smulRight (f.n z)) :=
    congrArg (fun a : J => a u) (he l).2
  have hs (u v : X) : f.g z.1 (z.2 u) (z.2 v) = g.g z.1 (z.2 u) (z.2 v) := by
    by_cases hu : u = 0
    · simp [hu]
    let l := lower f z u
    have hp : l u ≠ 0 := (f.pos z hf u hu).ne'
    have ha : fderiv ℝ f.n z (z.2 u,0) = fderiv ℝ g.n z (z.2 u,0) := by
      simpa only [ContinuousLinearMap.zero_apply,zero_smul] using hd 0 u
    have hb := congrArg₂ (fun v w : V => v - w) (hd l u) ha
    have hsub : ((z.2 u,l u • l.smulRight (f.n z)) : Jet) - (z.2 u,0) =
        l u • ((0,l.smulRight (f.n z)) : Jet) := by simp [Prod.smul_mk]
    dsimp only at hb
    rw [← map_sub,← map_sub,hsub,map_smul,map_smul] at hb
    have hc := smul_right_injective V hp hb
    dsimp only [l] at hc
    rw [f.dn_tilt hf,up_lower hf,hn,g.dn_tilt hg] at hc
    have h := g.raise z hg (lower f z u) v
    rw [← hc] at h
    exact h.symm
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  obtain ⟨r,u,hx⟩ := f.split hf x
  obtain ⟨s,v,hy⟩ := f.split hf y
  rw [hx,hy]
  simp only [map_add,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    f.unit z hf,f.orth z hf,f.sym z hf (z.2 u) (f.n z),hs u v]
  rw [hn,g.unit z hg,g.orth z hg,g.sym z hg (z.2 u) (g.n z),g.orth z hg]

theorem distinguish (hf : z ∈ f.dom) (hg : z ∈ g.dom)
    (hd : f.g z.1 ≠ g.g z.1 ∨ f.n z ≠ g.n z) :
    ∃ l : Cov, ∃ a : Sensor,
      a (normalJet f (bend l (f.n z) z)) ≠ a (normalJet g (bend l (f.n z) z)) := by
  have h : ∃ l, normalJet f (bend l (f.n z) z) ≠ normalJet g (bend l (f.n z) z) := by
    by_contra! he
    obtain ⟨he₁,he₂⟩ := recover hf hg he
    exact hd.elim (· he₁) (· he₂)
  obtain ⟨l,hl⟩ := h
  exact ⟨l,SeparatingDual.exists_separating_of_ne (R:=ℝ) hl⟩

#print axioms recover
#print axioms distinguish
end Auto
end ADM.Slice.Local.Slope
