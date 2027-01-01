import GowdyVolumeRobust
import GowdyVolumeBandTest
import GowdyVolumeGapCov

/-! # Narrow positive momentum probes for directed discrimination -/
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
open ArealFourier (tensor tensor_norm tensor_ae W_tensor)
open VolumeBandTest (InBand)

section Band
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {P Q : Model H}

def born (D : Cut P) (c t : ℝ) (x : Kin H) : ℝ :=
  ‖(crossing D.model c).event (measurableSet_Iic (a := t)) x‖^2

/-- A normalized scalar packet with a specified radiation vector and momentum band. -/
def Witness (D : Cut P) (F : Cut Q) (v : H) (s R c t z : ℝ) : Prop :=
  ∃ f : Weyl.H, ‖f‖ = 1 ∧ InBand s R f ∧
    z < born D c t (tensor f v) - born F c t (tensor f v)

variable {D : Cut P} {F : Cut Q} {v : H} {s R c t z : ℝ}

theorem born_control (D : Cut P) (c t : ℝ) {x y : Kin H} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |born D c t x - born D c t y| ≤ 2 * ‖x-y‖ := by
  let L := crossing D.model c
  have h := abs_norm_sub_norm_le (L.event (measurableSet_Iic (a := t)) x)
    (L.event (measurableSet_Iic (a := t)) y)
  rw [← map_sub] at h
  rw [born,born,sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine mul_le_mul ?_ (h.trans (L.event_le _ _)) (abs_nonneg _) (by norm_num)
  exact (add_le_add ((L.event_le _ _).trans_eq hx) ((L.event_le _ _).trans_eq hy)).trans_eq
    (by norm_num)

theorem born_move (D : Cut P) (c d t : ℝ) (f : Weyl.H) (v : H) :
    born D d t (tensor (Weyl.W 0 (d-c) f) v) = born D c t (tensor f v) := by
  rw [born,born,← W_tensor,← LinearIsometryEquiv.norm_map (ArealFree.W 0 (d-c))
    ((crossing D.model c).event _ _),VolumeCrossing.move,show c + (d-c) = d by ring]

theorem Witness.move (h : Witness D F v s R c t z) (d : ℝ) : Witness D F v s R d t z := by
  obtain ⟨f,hf,hb,he⟩ := h
  refine ⟨Weyl.W 0 (d-c) f,(LinearIsometryEquiv.norm_map _ _).trans hf,hb.modulate _,?_⟩
  rwa [born_move,born_move]

theorem Witness.positive (h : Witness D F v s R c t z) (hv : ‖v‖ = 1) (hp : R < s) :
    ∃ f : Weyl.H, ‖f‖ = 1 ∧ InBand s R f ∧ ArealEnergy.Positive (tensor f v) ∧
      ‖tensor f v‖ = 1 ∧ z < born D c t (tensor f v) - born F c t (tensor f v) := by
  obtain ⟨f,hf,hb,he⟩ := h
  refine ⟨f,hf,hb,?_,by rw [tensor_norm,hf,hv,mul_one],he⟩
  filter_upwards [hb,tensor_ae f v] with k hk hkv
  intro hneg
  rw [hkv,hk (fun h => by linarith [h.1]),zero_smul]

end Band
variable {E : ℕ → Type} [∀ n, NormedAddCommGroup (E n)]
  [∀ n, InnerProductSpace ℂ (E n)] [∀ n, CompleteSpace (E n)]
  {A B : ∀ n, Model (E n)} {v w : ∀ n, E n} {s : ℕ → ℝ} {c t : ℝ}
variable (D : ∀ n, Cut (A n)) (F : ∀ n, Cut (B n))
  {R ε C : ℝ}

theorem upper_of_no_test (hv : ∀ n, ‖v n‖ = 1) (hε : 0 < ε)
    (hu : ∀ n, ¬ Witness (D n) (F n) (v n) (s n) n c t (1-ε)) :
    Upper D F v s c t (1-ε/2) := by
  intro g hg
  obtain ⟨r,_,hr⟩ := VolumeBandTest.approximate g hg (show 0 < ε/8 by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop r)] with n hn
  obtain ⟨f,hf,hb,ha⟩ := hr (s n) ((D n).action 0 t)
  let x := tensor f (v n)
  let y := run ((D n).action 0 t) (encode (s n) (v n) g)
  have hx : ‖x‖ = 1 := by simp only [x,tensor_norm,hf,hv,mul_one]
  have hy : ‖y‖ = 1 := by
    dsimp only [y]
    rw [LinearIsometryEquiv.norm_map,encode_norm,hv,hg,mul_one]
  have hd : ‖x-y‖ < ε/8 := ha _ (hv n)
  have hu' : born (D n) c t x - born (F n) c t x ≤ 1-ε :=
    le_of_not_gt fun h => hu n ⟨f,hf,hb.mono hn,h⟩
  change born (D n) c t y - born (F n) c t y ≤ _
  linarith only [hu',hd,(abs_le.mp (born_control (D n) c t hx hy)).1,
    (abs_le.mp (born_control (F n) c t hx hy)).2]

#print axioms born_control
#print axioms born_move
#print axioms Witness.move
#print axioms Witness.positive
#print axioms upper_of_no_test

end ADM.Gowdy.VolumeRobust
