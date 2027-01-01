import TorusCanonicalWordBoxField
/-! # Uniform physical firing on a fixed coefficient box and number cutoff -/

noncomputable section
namespace ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate Real
open AntiWick.Infinite (neutral End)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window)
open TorusSpace (R)
open ADM.Slice.Tidal
open ADM.Slice.GraphFlux (Spacelike Data Index probeFactor)
open ADM.Slice.GraphFlux.ProperNormal.Horizon
open ADM.Slice.Pointer (Ports Gate)
open ADM.Slice.Block (join)
open Fock.Lift (Reserve)
open Pair.Sample (IsPOVM ev)
set_option synthInstance.maxHeartbeats 330000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1000000
set_option maxRecDepth 3900
variable {E : Fock.Lift.Scheme} {s c a : ℝ} {u : Atlas s c}
  {ρ : TorusQuantum.Width} {w : Window u a} {J : Reserve E} {D : Layout J}
  {K : Set Fock.Space} {ε C h : ℝ} {P : Apparatus ρ w D}
  {N : ℝ → ℕ} {n m : ℕ} {b : Trial} {α : ℝ} {β : ScaleTT.Frame}
  {l v : Word}


open ADM.Slice (kick)
variable (P : Apparatus ρ w D)

theorem generator_box (m n : ℕ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t : Reading a, ∀ x ∈ K, ∀ z : Box m,
      ‖(P.fixed h (boxField n z)).val (compareAt P h β t x) -
        compareAt P h β t (boxField n z x)‖ < ε := by
  obtain ⟨Y,hY,hy⟩ := sweep s c a hK
  have hf := field_continuous n m
  let M := Real.sqrt ((∑' k, (m:ℝ)^2 * decay k ^ 2) * (4*(n:ℝ)+2))
  have hM (z : Box m) : ‖boxField n z‖ ≤ M := by
    refine (Fock.Bounded.B_norm n (box_sum z) (box_zero z)).trans
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    refine (box_sum z).tsum_le_tsum (fun k => ?_) (decay_square.mul_left _)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (box_bound z k) _
  filter_upwards [P.value_limit (B:=fun z : Box m => boxField n z) (C:=M)
    hM (fun x => hf.clm_apply continuous_const) hY he]
    with h hh β hm t x hx z
  have hp := hh β hm _ (hy x hx t).2 t z
  rw [radiation,radiate_apply,free_cancel'] at hp
  let W := clockU (atPlanck β h) ρ w t.val
  rw [← W.norm_map,map_sub,Apparatus.value,observe_apply] at hp
  dsimp only [W] at hp
  rw [LinearIsometryEquiv.apply_symm_apply] at hp
  exact hp

/-- The bound here is on the generator cutoff error, before replacing
    the bounded radiation pulse by the unbounded-field unitary. -/
theorem gap_box (m n : ℕ) (C : ℝ) (hK : IsCompact K) (he : 0 < ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ β : ScaleTT.Frame, Pair.Matched s β →
      ∀ t : Reading a, ∀ x ∈ K, ∀ q : Source, (∃ z : Box m, array z = q.array) →
      ∀ r : ℝ, |r| ≤ C → gap P q n h β t r x < ε := by
  have hk : Continuous (fun p : ℝ × Box m => kick p.1 (boxField n p.2)) :=
    NormedSpace.exp_continuous.comp
      ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).smul
        ((field_continuous n m).comp continuous_snd))
  have hY := (((isCompact_Icc (a:= -C) (b:=C)).prod (isCompact_univ (X:=Box m))).prod hK).image
    ((hk.comp continuous_fst).clm_apply continuous_snd)
  let η := ε/(|C|+1)
  have hη : 0 < η := by unfold η; positivity
  filter_upwards [generator_box P m n hY hη] with h hh β hm t x hx q hq l hl
  obtain ⟨z,hz⟩ := hq
  refine (Kick.bound (q.field n) (generator_sa P q n h)
    (compareAt P h β t) x hl (ε:=η) ?_).trans_lt ?_
  · intro r hr
    have h' := hh β hm t _ ⟨((r,z),x),⟨⟨abs_le.mp hr,mem_univ _⟩,hx⟩,rfl⟩ z
    dsimp only [Function.comp_def] at h'
    rw [field_of_array hz] at h'
    exact h'.le
  exact (mul_lt_mul_of_pos_left ((hl.trans (le_abs_self C)).trans_lt (lt_add_one _)) hη).trans_eq
    (div_mul_cancel₀ ε (by positivity : |C| + 1 ≠ 0))

#print axioms generator_box
#print axioms gap_box

end ADM.Quantum.Osgood.Quadratic.Canonical.Surface.Coherent
