import SliceFluxDeformGate

/-! # Moving graph inverses are jointly continuous along any lapse -/
noncomputable section
namespace ADM.Slice.GraphFlux
open Filter Set TorusSpace
open scoped Topology ContDiff Real
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 1200000
open Quantum
open Quantum.LatticeTT (Lattice freq)
set_option synthInstance.maxSize 3600
set_option maxRecDepth 3900

variable {T : R}


open Classical in
/-- A total representative used to state derivatives. Only germs at
spacelike graphs occur in these derivatives. -/
def inverseAt (T : R) (F : Data) : Data :=
  if h : Spacelike T then solve h F else 0

theorem inverseAt_eq (h : Spacelike T) (F : Data) : inverseAt T F = solve h F :=
  dif_pos h

theorem mag_cont (T M : R) (x : Point) :
    ContinuousAt (fun y : ℝ × Point => eval y.2 (mag (normal (T + y.1 • M)))) (0,x) := by
  simp only [mag,normal,Fin.sum_univ_three,map_pow,map_add,Derivation.map_smul]
  have hc (i : I) := ((Variation.line (chart.d i T) (chart.d i M)).joint x).pow 2
  exact ((hc 0).add (hc 1)).add (hc 2)

theorem Spacelike.line (h : Spacelike T) (M : R) :
    ∀ᶠ s : ℝ in 𝓝 0, Spacelike (T+s • M) := by
  apply uniform_cell (fun s : ℝ => mag (normal (T+s • M))) (fun z => z<1)
  intro x
  exact (mag_cont T M x).eventually (gt_mem_nhds (by simpa using h x))

theorem pencil_cont (L : Data →ₗ[R] R) (T M : R) (F : Data) (x : Point) :
    ContinuousAt (fun y : ℝ × Point => eval y.2 (L (pencil (normal (T+y.1 • M)) F))) (0,x) := by
  have hs (t : ℝ) (v : Data) : L (t • v) = t • L v := (L.restrictScalars ℝ).map_smul _ _
  simp only [pencil_line,map_add,hs]
  exact (Variation.line _ _).joint x

theorem pencil2_cont (L : Data →ₗ[R] R) (T M : R) (F : Data) (x : Point) :
    ContinuousAt (fun y : ℝ × Point => eval y.2
      (L (pencil (normal (T+y.1 • M)) (pencil (normal (T+y.1 • M)) F)))) (0,x) := by
  have hs (t : ℝ) (v : Data) : L (t • v) = t • L v := (L.restrictScalars ℝ).map_smul _ _
  have hp (t : ℝ) (A : R) (v : Data) :
      pencil (normal A) (t • v) = t • pencil (normal A) v :=
    ((pencil (normal A)).restrictScalars ℝ).map_smul _ _
  have hh := (pencil_cont L T M (pencil (normal T) F) x).add
    (continuousAt_fst.mul (pencil_cont L T M (pencil (normal M) F) x))
  apply hh.congr
  filter_upwards with y
  simp only [pencil_line T M y.1 F,map_add,hp,hs,map_smul,smul_eq_mul]

theorem inverse_cont (h : Spacelike T) (M : R) (L : Data →ₗ[R] R) (F : Data) (x : Point) :
    ContinuousAt (fun y : ℝ × Point => eval y.2 (L (inverseAt (T+y.1 • M) F))) (0,x) := by
  have hv := (pencil_cont L T M F x).add (pencil2_cont L T M F x)
  have hd := (continuousAt_const (y:=(1:ℝ))).sub (mag_cont T M x)
  have he := hd.inv₀ (by simpa only [zero_smul,add_zero] using (sub_pos.mpr (h x)).ne')
  apply ((Variation.fixed (L F) x).add (he.mul hv)).congr
  filter_upwards [continuousAt_fst.tendsto.eventually (h.line M)] with y hy
  simp only [inverseAt_eq hy,solve,map_add,map_smul,smul_eq_mul,margin,map_mul,reciprocal_eval,map_sub,map_one]

#print axioms Spacelike.line
#print axioms inverse_cont
end ADM.Slice.GraphFlux
