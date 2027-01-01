import SliceSpatialActionBase

/-! Exact covariance of the unrestricted anti-Wick operator and spatial metric. -/
noncomputable section
namespace ADM.Slice.NeutralPoint
open Quantum Filter Set MeasureTheory
open scoped Topology Real InnerProductSpace ComplexConjugate
open TorusSpace (Point axis)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open AntiWick (character turn)
open AntiWick.Infinite (AllMode AllOcc neutral component momentum Space End operator operator_inner operator_norm operator_selfAdjoint analyze analyze_sum mode law law_integral_turn)
open TorusUnitary (Path)
open Osgood (Detector TimeContinuous clockK clock_regular atPlanck)
set_option synthInstance.maxHeartbeats 340000
set_option synthInstance.maxSize 3900
set_option maxHeartbeats 1600000
variable {s c a : ℝ} {u : Atlas s c}

open TorusAtlas.Clip.Defect (pull pull_mode pull_ae)

theorem rotor_pull (j : I) (θ : ℝ) (v : Space) :
    pull (AntiWick.Infinite.component j) θ (analyze AllMode v) =
      analyze AllMode (rotor j θ v) := by
  refine ((pull _ _).toContinuousLinearMap.hasSum (analyze_sum v)).unique ?_
  refine (analyze_sum (rotor j θ v)).congr_fun fun μ => ?_
  change pull (AntiWick.Infinite.component j) θ (v μ • mode μ) =
    (rotor j θ v) μ • mode μ
  rw [rotor_entry,map_smul,pull_mode,smul_smul,mul_comm]

theorem rotor_ae (j : I) (θ : ℝ) (v : Space) :
    ⇑(analyze AllMode (rotor j θ v)) =ᵐ[law AllMode]
      (analyze AllMode v) ∘ turn (AntiWick.Infinite.component j) θ := by
  rw [← rotor_pull]
  exact pull_ae _ _ _

/-- Pullback covariance before compression. Neither symbol has to be invariant. -/
theorem rotor_conjugate (j : I) (θ : ℝ) {f g : Labels → ℝ} {C D : ℝ}
    (hf : Measurable f) (hb : ∀ z, |f z| ≤ C) (hg : Measurable g) (hd : ∀ z, |g z| ≤ D)
    (he : ∀ z, f (turn (AntiWick.Infinite.component j) θ z) = g z) (v : Space) :
    rotor j θ (operator f hf hb v) = operator g hg hd (rotor j θ v) := by
  apply ext_inner_left ℂ
  intro y
  obtain ⟨y,rfl⟩ : ∃ u, y = rotor j θ u := ⟨_,(rotor_cancel j θ y).symm⟩
  rw [(rotor j θ).inner_map_map,operator_inner,operator_inner,
    ← law_integral_turn (AntiWick.Infinite.component j) θ]
  apply integral_congr_ae
  filter_upwards [rotor_ae j θ v,rotor_ae j θ y] with z hx hy
  rw [hx,hy,he]
  rfl

theorem rotor_probe (j : I) (θ : ℝ) (D : Detector) (v : Space) :
    rotor j θ (D.toProbe.op v) = D.toProbe.op (rotor j θ v) :=
  rotor_conjugate j θ D.measurable D.bounded D.measurable D.bounded (D.invariant j θ) v

theorem T_probe (d : X) (D : Detector) (v : Space) :
    T d (D.toProbe.op v) = D.toProbe.op (T d v) := by
  rw [T_apply,rotor_probe,rotor_probe,rotor_probe,T_apply]

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h t : ℝ)

theorem pointFull_rotor (j : I) (θ : ℝ) (x : X) (i k : I) (v : Space) :
    rotor j θ (pointFull β ρ w h t x i k v) =
      pointFull β ρ w h t (x + θ • axis j) i k (rotor j θ v) := by
  apply rotor_conjugate
  intro z
  unfold value
  rw [metric_turn]
  rfl

theorem pointFull_covariant (d x : X) (i k : I) (v : Space) :
    T d (pointFull β ρ w h t x i k v) =
      pointFull β ρ w h t (d+x) i k (T d v) := by
  have hs : x + d 0 • axis 0 + d 1 • axis 1 + d 2 • axis 2 = d + x := by
    funext j
    fin_cases j <;> simp [axis] <;> apply add_comm
  rw [T_apply,pointFull_rotor,pointFull_rotor,pointFull_rotor,hs,T_apply]

theorem pointFull_selfAdjoint (x : X) (i k : I) :
    IsSelfAdjoint (pointFull β ρ w h t x i k) :=
  operator_selfAdjoint _ _ _

theorem norm_le_of_covariant {A : X → Space →L[ℂ] Space}
    (hc : ∀ d x v, T d (A x v) = A (d+x) (T d v)) (x y : X) :
    ‖A x‖ ≤ ‖A y‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  have he := hc (x-y) y (T (-(x-y)) v)
  rw [T_cancel,sub_add_cancel] at he
  rw [← he,(T _).norm_map]
  simpa only [LinearIsometry.norm_map] using (A y).le_opNorm (T (-(x-y)) v)

theorem pointFull_norm (x y : X) (i k : I) :
    ‖pointFull β ρ w h t x i k‖ = ‖pointFull β ρ w h t y i k‖ := by
  have hle := norm_le_of_covariant (A := fun z => pointFull β ρ w h t z i k)
    (fun d z => pointFull_covariant β ρ w h t d z i k)
  exact le_antisymm (hle x y) (hle y x)

theorem pointFull_bound (i k : I) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖pointFull β ρ w h t x i k‖ ≤ C :=
  ⟨‖pointFull β ρ w h t 0 i k‖,norm_nonneg _,fun x => (pointFull_norm β ρ w h t x 0 i k).le⟩

#print axioms rotor_conjugate
#print axioms T_probe
#print axioms pointFull_covariant
#print axioms pointFull_selfAdjoint
#print axioms pointFull_norm
#print axioms pointFull_bound

end ADM.Slice.NeutralPoint
