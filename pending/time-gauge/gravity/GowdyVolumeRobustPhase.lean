import GowdyVolumeRobustBase
import GowdyVolumeRunTrack

/-! # Detecting a scalar mismatch by directed probability tests -/
noncomputable section
namespace ADM.Gowdy.VolumeRobust
open Filter
open scoped BigOperators Topology
set_option synthInstance.maxHeartbeats 250000
set_option synthInstance.maxSize 3200
set_option maxHeartbeats 850000
set_option maxRecDepth 3000

open Set MeasureTheory History VolumeProp VolumePhase VolumeStrong VolumeChannel
open VolumeFlow VolumeSequence VolumeSubtract
open VolumeCrossing (crossing)
open scoped InnerProductSpace ENNReal

section Distance
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P Q : Model H}

def gap (D : Cut P) (F : Cut Q) (c t : ℝ) : ℝ :=
  ‖(crossing D.model c).event (measurableSet_Iic (a := t)) -
    (crossing F.model c).event (measurableSet_Iic (a := t))‖

theorem gap_le (D : Cut P) (F : Cut Q) (c t : ℝ) : gap D F c t ≤ 1 :=
  VolumeKickTest.distance_le _ _ _

theorem gap_comm (D : Cut P) (F : Cut Q) (c t : ℝ) : gap D F c t = gap F D c t :=
  norm_sub_rev _ _


def tested (D : Cut P) (F : Cut Q) (v : H) (s c t : ℝ) (g : Weyl.H) : ℝ :=
  let x := run (D.action 0 t) (encode s v g)
  ‖(crossing D.model c).event (measurableSet_Iic (a := t)) x‖^2 -
    ‖(crossing F.model c).event (measurableSet_Iic (a := t)) x‖^2

end Distance
variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
  {A B : ∀ n, Model (E n)} {v w : ∀ n, E n} {s : ℕ → ℝ} {c t : ℝ}
variable (D : ∀ n, Cut (A n)) (F : ∀ n, Cut (B n))
  {R ε C : ℝ}

def Upper (u : ∀ n, E n) (p : ℕ → ℝ) (x y z : ℝ) : Prop :=
  ∀ g : Weyl.H, ‖g‖ = 1 → ∀ᶠ n in atTop, tested (D n) (F n) (u n) (p n) x y g ≤ z

theorem Upper.along {D : ∀ n, Cut (A n)} {F : ∀ n, Cut (B n)}
    (hu : Upper D F v s c t R) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    @Upper (fun n => E (φ n)) (fun _ => inferInstance) (fun _ => inferInstance)
      (fun _ => inferInstance) (fun n => A (φ n)) (fun n => B (φ n))
      (fun n => D (φ n)) (fun n => F (φ n)) (fun n => v (φ n)) (s ∘ φ) c t R :=
  fun g hg => hφ.tendsto_atTop.eventually (hu g hg)

theorem upper_of_gap (hv : ∀ n, ‖v n‖ = 1) (hu : ∀ n, gap (D n) (F n) c t ≤ R) :
    Upper D F v s c t R := by
  intro g hg
  refine Eventually.of_forall fun n => le_trans ?_ (hu n)
  unfold tested gap
  apply VolumeKickTest.probability_le
  rw [LinearIsometryEquiv.norm_map,encode_norm,hv n,hg,mul_one]

/-- A finite mismatch forces a directed probability difference above any threshold below one. -/
theorem detects {a b r : ℝ} (hv : ∀ n, ‖v n‖ = 1) (hs : Tendsto s atTop atTop)
    (hA : Tracks A v s (fun _ => t) (fun _ => a))
    (hB : Tracks B v s (fun _ => t) (fun _ => b)) (h : b - r < a)
    (hr : ∀ᶠ n in atTop, r * (s n)^2 ≤ (F n).action 0 t - (D n).action 0 t)
    (c : ℝ) (hR : R < 1) :
    ∃ g : Weyl.H, ‖g‖ = 1 ∧ ∀ᶠ n in atTop, R < tested (D n) (F n) (v n) (s n) c t g := by
  obtain ⟨g,hg,h₀,h₁⟩ := VolumeBranch.scalar_at
    (d := fun _ => b-r) (e := fun _ => a) (t := t) h c
  have hₐ := VolumeRunTrack.probability hv hs hA 0 g c
  have hᵦ := VolumeRunTrack.probability hv hs hB r g c
  simp only [sub_zero,zero_mul,neg_zero,VolumeSubtract.run_zero,h₁,ENNReal.toReal_one] at hₐ
  rw [h₀,ENNReal.toReal_zero] at hᵦ
  have hlim := hₐ.sub hᵦ
  rw [sub_zero] at hlim
  refine ⟨g,hg,?_⟩
  filter_upwards [hr,hlim.eventually (lt_mem_nhds hR)] with n hn hx
  refine hx.trans_le ?_
  dsimp only [tested]
  rw [VolumePhaseContrast.event_cancel,VolumePhaseContrast.event_run]
  apply sub_le_sub_left
  exact VolumePhaseContrast.right_mono c ((history (B n)).U 0 t (encode (s n) (v n) g))
    (by linarith only [hn])

/-- Subsequence version of the obstruction. No upper bound on the cut itself. -/
theorem obstruct (hv : ∀ n, ‖v n‖ = 1) (hs : Tendsto s atTop atTop)
    (hA : Concentrates A v s) (hB : Concentrates B v s)
    (hb : ∀ n, |action (A n) (v n) (s n) t| ≤ C ∧ |action (B n) (v n) (s n) t| ≤ C)
    (hε : 0 < ε) (hR : R < 1)
    (hu : Upper D F v s c t R)
    (hr : ∀ n, (action (B n) (v n) (s n) t - action (A n) (v n) (s n) t + ε) *
      (s n)^2 ≤ (F n).action 0 t - (D n).action 0 t) : False := by
  obtain ⟨φ,a,b,hφ,ha,hb'⟩ := compact hb
  have h₀ := hs.comp hφ.tendsto_atTop
  have hv' : ∀ i, ‖v (φ i)‖ = 1 := fun i => hv _
  have hp := track (E := fun i => E (φ i)) (t := t) hv' h₀ (along hA hφ) ha
  have hq := track (E := fun i => E (φ i)) (t := t) hv' h₀ (along hB hφ) hb'
  let r := b-a+ε/2
  have hel := ((hb'.sub ha).add_const ε).eventually (lt_mem_nhds (show r < b-a+ε by
    dsimp [r]; linarith))
  have hh : ∀ᶠ i in atTop, r * (s (φ i))^2 ≤
      (F (φ i)).action 0 t - (D (φ i)).action 0 t := by
    filter_upwards [hel] with i hi
    exact (mul_le_mul_of_nonneg_right hi.le (sq_nonneg _)).trans (hr (φ i))
  have hlim := detects (E := fun i => E (φ i)) (fun i => D (φ i)) (fun i => F (φ i))
    hv' h₀ hp hq (show b-r < a by dsimp [r]; linarith) hh c hR
  obtain ⟨g,hg,hd⟩ := hlim
  obtain ⟨i,hi,hj⟩ := (hd.and (hφ.tendsto_atTop.eventually (hu g hg))).exists
  exact hi.not_ge hj

#print axioms gap_le
#print axioms gap_comm
#print axioms Upper.along
#print axioms upper_of_gap
#print axioms detects
#print axioms obstruct

end ADM.Gowdy.VolumeRobust
