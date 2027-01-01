import SplitSqueezeMoving
import SplitKinExit

/-! # Every strong accumulation point is a scalar vacuum subtraction -/
noncomputable section
namespace ADM.Split.Squeeze
open SplitLimit SplitWick TorusSpace Finset Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open SplitADM Repeat FlatPair
variable {n : ℕ}
attribute [local irreducible] SplitADM.kinetic SplitADM.potential Moment.cell Moment.A

open scoped InnerProductSpace
variable {α : Type} {l : Filter α} {s : α → ℕ} {d r : α → ℝ} {c : α → ℂ}

theorem exitP (hs : Tendsto s l atTop) {z : Finite.Space}
    (h : Tendsto (fun j => Finite.embed
      (state (s j) (d j) (r j) - c j • (1 : Repeat.State))) l (𝓝 z)) :
    Tendsto (fun j => kineticCost (s j) (d j) (r j)) l (𝓝 0) := by
  have hp := potential_vanishes (exitQ hs h)
  have h' := h.sub hp
  rw [sub_zero] at h'
  have hK : Tendsto (fun j => Finite.embed
      ((r j:ℂ)^2 • value (s j) (d j) kinetic - c j • (1 : Repeat.State))) l (𝓝 z) := by
    apply h'.congr
    intro j
    rw [←map_sub,split,add_sub_right_comm,add_sub_cancel_right]
  simpa only [kineticCost,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] using
    Kin.exit_necessary hs d (fun j => (r j : ℂ)^2) c hK

/-- A strong limit of the corrected output can only be the limiting vacuum subtraction. -/
theorem exit_iff [l.NeBot] (hs : Tendsto s l atTop) (z : Finite.Space) :
    Tendsto (fun j => Finite.embed
      (state (s j) (d j) (r j) - c j • (1 : Repeat.State))) l (𝓝 z) ↔
    Tendsto (fun j => cost (s j) (d j)) l (𝓝 0) ∧
    Tendsto (fun j => kineticCost (s j) (d j) (r j)) l (𝓝 0) ∧
    ∃ a : ℂ, Tendsto c l (𝓝 a) ∧ z = -(a • Finite.embed (1:Repeat.State)) := by
  constructor
  · intro h
    have hq := exitQ hs h
    have hp := exitP hs h
    have hz := (sufficient hq hp).sub h
    let u := Finite.embed (1:Repeat.State)
    have h1 : ⟪u,u⟫_ℂ = 1 := by
      unfold u
      rw [Finite.realizes.inner,Grid.gram_unit,MvPolynomial.coeff_zero_one]
    simp only [map_sub,sub_sub_cancel,zero_sub,map_smul] at hz
    have ha : Tendsto c l (𝓝 ⟪u,-z⟫_ℂ) := by
      have b : Tendsto (fun j => ⟪u,c j • u⟫_ℂ) l (𝓝 ⟪u,-z⟫_ℂ) :=
        tendsto_const_nhds.inner hz
      simpa only [inner_smul_right,h1,mul_one] using b
    exact ⟨hq,hp,_,ha,neg_eq_iff_eq_neg.mp (tendsto_nhds_unique hz (ha.smul_const u))⟩
  · rintro ⟨hq,hp,a,ha,rfl⟩
    simp only [map_sub,map_smul]
    simpa only [zero_sub] using (sufficient hq hp).sub (ha.smul_const (Finite.embed (1:Repeat.State)))

#print axioms exitP
#print axioms exit_iff

end ADM.Split.Squeeze
