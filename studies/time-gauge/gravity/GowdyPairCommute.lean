import GowdyPairPullback
import GowdyWeylEvolution

/-! # Gauge-compatible evolution of paired real modes

The squeezed vacuum of two identically transformed modes is radial,
including its phase. Its Weyl translates then determine the commutator
on the full Hilbert space. The result allows independent scalar phases
in the two implementers.
-/
noncomputable section
namespace ADM.Gowdy.Weyl
open MeasureTheory Set Filter
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1150000

open UV

theorem pair_covariance (M : Step) (A B : Unitary) (ha : Implements M A)
    (hb : Implements M B) (z : Label) (f : H₂) :
    pair A B (W₂ z f) = W₂ (Label.transfer M z) (pair A B f) := by
  refine ket₂_total.ext (A := (W₂ z).trans (pair A B))
    (B := (pair A B).trans (W₂ (Label.transfer M z))) ?_ f
  rintro ⟨x,y⟩
  simp only [LinearIsometryEquiv.trans_apply,W₂,pair_ket₂,ha _ _ _,hb _ _ _,Label.transfer]

theorem R_gaussian (θ u s : ℝ) (hu : 0 < u) :
    R θ (ket₂ (gaussian u s hu) (gaussian u s hu)) =
      ket₂ (gaussian u s hu) (gaussian u s hu) :=
  R_radial θ _ (radial u s) (gaussian₂_ae u s hu)

theorem R_chosen (θ : ℝ) (M : Step) (h : M.det = 1) :
    R θ (ket₂ (chosen M h) (chosen M h)) = ket₂ (chosen M h) (chosen M h) := by
  rw [chosen,ket₂_smul_left,ket₂_smul_right,map_smul,map_smul,squeezed,R_gaussian]

theorem R_pair_vacuum (θ : ℝ) (M : Step) (h : M.det = 1) (A B : Unitary)
    (ha : Implements M A) (hb : Implements M B) :
    R θ (pair A B vacuum₂) = pair A B vacuum₂ := by
  obtain ⟨a,_,ea⟩ := unique_phase M h A ha
  obtain ⟨b,_,eb⟩ := unique_phase M h B hb
  rw [vacuum₂,pair_ket₂,ea,eb,U_vacuum,ket₂_smul_left,ket₂_smul_right,
    map_smul,map_smul,R_chosen]

theorem R_commute_implements (θ : ℝ) (M : Step) (h : M.det = 1) (A B : Unitary)
    (ha : Implements M A) (hb : Implements M B) (f : H₂) :
    R θ (pair A B f) = pair A B (R θ f) := by
  refine coherent_total.ext (A := (pair A B).trans (R θ))
    (B := (R θ).trans (pair A B)) ?_ f
  intro z
  simp only [LinearIsometryEquiv.trans_apply,← W₂_vacuum,pair_covariance M A B ha hb,
    R_W₂,R_pair_vacuum θ M h A B ha hb,R_vacuum,Label.rot_transfer]

theorem R_commute (θ : ℝ) (M : Step) (h : M.det = 1) (f : H₂) :
    R θ (pair (U M h) (U M h) f) = pair (U M h) (U M h) (R θ f) :=
  R_commute_implements θ M h _ _ (covariance M h) (covariance M h) f

theorem R_evolve (θ : ℝ) {k : ℝ} (hk : 0 < k) (s t : Time) (f : H₂) :
    R θ (pair (evolve hk s t) (evolve hk s t) f) =
      pair (evolve hk s t) (evolve hk s t) (R θ f) :=
  R_commute_implements θ _ (scaled_det hk s.property t.property) _ _
    (evolve_covariance hk s t) (evolve_covariance hk s t) f

theorem pair_U_overlap (M : Step) (h : M.det = 1) :
    ⟪vacuum₂,pair (U M h) (U M h) vacuum₂⟫_ℂ = ((1 / ‖M.alpha‖:ℝ):ℂ) := by
  rw [pair_overlap,vacuum_positive,← Complex.ofReal_mul,
    Real.mul_self_sqrt (one_div_nonneg.mpr (norm_nonneg _))]

theorem pair_U_continuous {k s : ℝ} (hk : 0 < k) (hs : 0 < s) (f : H₂) :
    Continuous (fun t : Time => pair (U (scaled k s t) (scaled_det hk hs t.property))
      (U (scaled k s t) (scaled_det hk hs t.property)) f) :=
  pair_continuous (A := fun t : Time => U (scaled k s t) (scaled_det hk hs t.property))
    (B := fun t : Time => U (scaled k s t) (scaled_det hk hs t.property))
    (scaled_strong hk hs) (scaled_strong hk hs) f

#print axioms pair_covariance
#print axioms R_chosen
#print axioms R_commute_implements
#print axioms R_commute
#print axioms R_evolve
#print axioms pair_U_overlap
#print axioms pair_U_continuous
end ADM.Gowdy.Weyl
