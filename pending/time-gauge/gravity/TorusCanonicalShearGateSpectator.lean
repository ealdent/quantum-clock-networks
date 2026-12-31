import TorusCanonicalShearGateSwap

/-! # Arbitrary fixed spectator words coexist with the sharp shear launch -/
noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open LatticeCharge (Site)
open AntiWick.Infinite (AllMode AllOcc Space neutral momentum End)
open Pair (left right distinct)
open ADM.Quantum.Motion
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
set_option synthInstance.maxHeartbeats 290000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1400000
set_option maxRecDepth 3500

open MeasureTheory
open AntiWick.Infinite (component operator diagonal diagonal_integrable analyze law
  vacuum vacuum_unit)
open AntiWick.Infinite.Packet (Labels Localized Controls)
open ADM.Slice.Kick (pulse pulse_norm pulse_inner pulse_unitary pulse_eq_kick pulse_localized
  label_start start)
variable {s c a T ε p h : ℝ} {u : Atlas s c} {γ : ℝ → TorusAtlas.State}
  {j : Fin 5} {ρ : TorusQuantum.Width}


namespace Spectator

theorem twist_inner (D : Twist) (x y : ↥neutral) : ⟪D.op x,D.op y⟫_ℂ = ⟪x,y⟫_ℂ :=
  D.iso.inner_map_map x.val y.val

theorem shear_only (D : Twist) (hd : D.leaves (.inl j))
    (A : Detector) (hl : ∀ k : AllMode, .inl j ≠ k →
      ∀ z b, A.value (Function.update z k b) = A.value z) :
    Commute D.op A.act := by
  have he : Commute D.full A.op := by
    apply SlotAlgebra.commute (fun k => Sum.inl j = k)
    · rintro k rfl
      exact D.fixes hd
    · intro k hk n m
      exact Fluct.E_commutes (C:=A.toProbe) (hl k hk) n m
  change D.op * A.act = A.act * D.op
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  exact DFunLike.congr_fun he.eq x.val

theorem twist_pulse (D : Twist) (hd : D.leaves (.inl j)) (a : ℝ) (ρ : TorusQuantum.Width)
    (h p : ℝ) : Commute D.op (pulse a ρ j h p) := by
  have he : Commute D.op (Readout.meter a ρ j h) := by
    refine shear_only D hd ((Readout.detector a ρ j).dilate (Real.sqrt h)) ?_
    intro k hk z b
    change TorusAtlas.Clip.single 1 ((a⁻¹ • shearX ρ)
      (Real.sqrt h • Function.update z k b (.inl j))) = _
    rw [Function.update_of_ne hk];rfl
  rw [pulse_eq_kick]
  exact ADM.Slice.kick_intertwine _ he.eq

theorem localized (D : Twist) (hd : D.leaves (.inl j)) (q : Launch u a j p T ε γ) (ha : 0 < a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) :
    Localized (Motion.label β ρ γ 0) (fun h => D.op (pulse a ρ j h p vacuum)) := by
  classical
  have hv := pulse_localized q ha β ρ
  have hS (x : ↥neutral) : ‖D.op x‖ = ‖x‖ := D.norm_op x
  have ho := fixed_localized ((hS vacuum).trans vacuum_unit)
  refine ⟨fun h hh => (hS _).trans (hv.unit h hh),?_⟩
  intro U hU η hη
  let α := Motion.label β ρ γ 0
  have hα (k : AllMode) (hk : k ≠ .inl j) : α k = 0 := by
    rw [show α = _ from label_start q β ρ]
    exact Pi.single_eq_of_ne hk _
  have hα' (i : Site) (b : Bool) : α (.inr (i,b)) = 0 :=
    hα _ (by intro e;cases e)
  rw [nhds_pi] at hU
  obtain ⟨J,V,hv',hsub⟩ := Filter.mem_pi'.mp hU
  choose d hdp hfit using fun k => Metric.mem_nhds_iff.mp (hv' k)
  let K := J.erase (.inl j)
  have hs : ∀ y : Labels, y ∈ box {.inl j} α d → y ∈ box K 0 d → y ∈ U := by
    intro y hy hz
    apply hsub
    intro k hk
    apply hfit k
    by_cases e : k = .inl j
    · exact hy k (Finset.mem_singleton.mpr e)
    · have h := hz k (Finset.mem_erase.mpr ⟨e,hk⟩)
      change dist (y k) (α k) < d k
      rw [hα k e]
      exact h
  filter_upwards [hv.control _ (box_mem {.inl j} α hdp) _ (half_pos hη),
    ho.control _ (box_mem K 0 hdp) _ (half_pos hη), self_mem_nhdsWithin]
    with h h₁ h₂ hh g hg hb _ _ he
  let A := miss {.inl j} α hα' d h
  let B := miss K 0 (fun _ _ => rfl) d h
  let Vh := pulse a ρ j h p
  have hA : Commute (D.op) A.act :=
    shear_only D hd A (fun k hk => miss_ignores _ _ _ _ _ (by simpa using hk.symm))
  have hB := shear_comm a ρ j h B (miss_ignores _ _ _ _ _ (Finset.notMem_erase _ _))
  have hsum (z : Labels) : g z ≤ A.value z + B.value z := by
    have hub := (le_abs_self _).trans (hb z)
    simp only [A,B,miss]
    split
    · rename_i hx
      split
      · rename_i hy
        rw [he z (hs _ hx hy),add_zero]
      · simpa using hub
    · split <;> linarith only [hub]
  refine (box_bound A B _ hg hb hsum).trans ?_
  have h₃ : (⟪D.op (Vh vacuum),A.act (D.op (Vh vacuum))⟫_ℂ).re ≤ η/2 := by
    rw [← ContinuousLinearMap.mul_apply A.act (D.op),hA.eq.symm,ContinuousLinearMap.mul_apply,twist_inner]
    exact miss_good hα' h₁
  have h₄ : (⟪D.op (Vh vacuum),B.act (D.op (Vh vacuum))⟫_ℂ).re ≤ η/2 := by
    have hcomm := twist_pulse D hd a ρ h p
    unfold Vh
    rw [← ContinuousLinearMap.mul_apply,hcomm.eq,ContinuousLinearMap.mul_apply,
      ADM.Slice.Kick.invisible ha ρ j hh p hB]
    exact miss_good (fun _ _ => rfl) h₂
  exact (add_le_add h₃ h₄).trans_eq (add_halves η)


theorem ket_localized (q : Launch u a j p T ε γ) (ha : 0 < a)
    (β : ScaleTT.Frame) (ρ : TorusQuantum.Width)
    {μ : AllOcc} (hm : momentum μ = 0) (hj : .inl j ∉ μ) :
    Localized (Motion.label β ρ γ 0)
      (fun h => pulse a ρ j h p (AntiWick.Infinite.ket μ hm)) := by
  let r : Fluct.Rest (Sum.inl j) := ⟨μ,hj⟩
  have he (h : ℝ) : (twist r hm).op (pulse a ρ j h p vacuum) =
      pulse a ρ j h p (AntiWick.Infinite.ket μ hm) := by
    rw [← ContinuousLinearMap.mul_apply,(twist_pulse _ (leaves r hm) a ρ h p).eq,
      ContinuousLinearMap.mul_apply,twist_vacuum]
  simpa only [he] using localized _ (leaves r hm) q ha β ρ

#print axioms ket_localized
end Spectator
end ADM.Quantum.Osgood.Quadratic.Canonical.ShearGate
