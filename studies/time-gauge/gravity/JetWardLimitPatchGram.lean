import JetWardLimitPatch

/-! # An alternating pair with its Ward identity tested only in one patch -/
noncomputable section
namespace ADM.Quantum.JetWard.Regulated
open TorusSpace Filter
open scoped Topology InnerProductSpace
set_option synthInstance.maxHeartbeats 260000
set_option maxHeartbeats 1450000

variable {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)] [∀ n, InnerProductSpace ℝ (E n)]
variable {ι : Type} {T : Net ι E} {q : R}

def SpatialOn [DecidableEq ι] [Fintype ι] (q : R) (T : Net ι E) : Prop :=
  ∀ h f g, (∀ i, q*f i = f i) → (∀ i, q*g i = g i) →
    Tendsto (fun n => ⟪response (fun _ => 1/2) h (T n) f,T n g⟫_ℝ +
      ⟪T n f,response (fun _ => 1/2) h (T n) g⟫_ℝ) atTop (𝓝 0)

variable {l : Filter ℕ} [l.NeBot] {B : Form ι}

theorem Gram.patch_ward [DecidableEq ι] [Fintype ι] (o : ι)
    (hb : Gram T l B) (hl : l ≤ atTop) (ht : Caps T) (hs : SpatialOn q T) :
    PatchWard o q B := by
  refine ⟨?_,hb.radical ht,?_⟩
  · intro x y
    exact tendsto_nhds_unique_of_eventuallyEq (hb x y) (hb y x)
      (Filter.Eventually.of_forall fun _ => real_inner_comm _ _)
  intro h x y hx hy
  induction hx with
  | add _ _ ih ik => simp only [map_add,LinearMap.add_apply]; linarith
  | zero => simp
  | smul r _ ih =>
    simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
    linear_combination r*ih
  | tensor f hf =>
    induction hy with
    | add _ _ ih ik => simp only [map_add]; linarith
    | zero => simp
    | smul r _ ih =>
      simp only [map_smul,smul_eq_mul]
      linear_combination r*ih
    | tensor g hg =>
      apply tendsto_nhds_unique ((hb _ _).add (hb _ _))
      simp only [linear_pure]
      simpa only [linear,JetWard.lift_response] using (hs h f g hf hg).mono_left hl


/-- Unlike the tests on nested Lie trees, use smooth spatial fields even
on the triple. This permits a cutoff around a separated spectator. -/
def FullSpatial {E : ℕ → Type*} [∀ n, NormedAddCommGroup (E n)]
    [∀ n, InnerProductSpace ℝ (E n)] {ι : Type} [DecidableEq ι] [Fintype ι]
    (T : Net ι E) : Prop :=
  ∀ h f g, Tendsto (fun n => ⟪response (fun _ => 1/2) h (T n) f,T n g⟫_ℝ +
      ⟪T n f,response (fun _ => 1/2) h (T n) g⟫_ℝ) atTop (𝓝 0)

#print axioms Gram.patch_ward
end ADM.Quantum.JetWard.Regulated
