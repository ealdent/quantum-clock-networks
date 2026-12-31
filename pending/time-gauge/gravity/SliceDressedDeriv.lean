import SliceDressedTransport

/-! # Strong derivatives of arbitrary dressed sections along plots -/
noncomputable section
namespace ADM.Slice.Dressed
open Quantum.TorusUnitary (Path)
open scoped Topology ContDiff InnerProductSpace
set_option synthInstance.maxHeartbeats 300000
set_option synthInstance.maxSize 3400
set_option maxHeartbeats 1300000

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {f : Frame} {S : Finset X} {R R₀ d : Surface} {U W : Surface → Surface}
  {A : Path E} {h : ℝ} {T : Surface → ℝ}

attribute [local instance] Quantum.TorusUnitary.Path.realE
variable {r τ : ℝ} {Y : ℝ → Surface} {x : X}

private theorem product_derivative (A : Path E) (κ : ℝ)
    {u : ℝ → E} {v : E} {t : ℝ → ℝ}
    (ht : HasDerivAt t τ r) (hu : HasDerivAt u v r) :
    HasDerivAt (fun z => A.U κ 0 (t z) (u z))
      (τ • A.generator κ (t r) (A.U κ 0 (t r) (u r)) + A.U κ 0 (t r) v) r := by
  let J := ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ
  have he := J.hasFDerivAt.comp_hasDerivAt (t r) (A.U_derivative κ 0 (t r))
  exact (he.scomp r ht).clm_apply hu

/-- Only a first derivative of the scalar reading along this plot is used. -/
theorem plot_derivative (Ψ : ↥(space A h T f S))
    (hy : Plot S Y r) (hg : Good f S (Y r))
    (ht : HasDerivAt (fun z => T (Y z)) τ r) :
    HasDerivAt (fun z => Ψ.val (Y z))
      (τ • A.generator h⁻¹ (T (Y r)) (Ψ.val (Y r)) +
        A.U h⁻¹ 0 (T (Y r)) (vary ((dress A h T f S).symm Ψ).val (Y r) (speed Y r))) r := by
  obtain ⟨Φ,rfl⟩ := (dress A h T f S).surjective Ψ
  rw [LinearEquiv.symm_apply_apply]
  have hΦ : Test f S Φ.val := Φ.property
  exact product_derivative A h⁻¹ ht (hΦ.speed_at hy hg)

/-- In particular, the derivative entering the infinitesimal deformation
exists for every section in the transported space. -/
theorem line_derivative (Ψ : ↥(space A h T f S))
    (hg : Good f S R) (hd : Regular S V d)
    (ht : HasDerivAt (fun z => T (line R d z)) τ 0) :
    HasDerivAt (fun z => Ψ.val (line R d z))
      (τ • A.generator h⁻¹ (T R) (Ψ.val R) +
        A.U h⁻¹ 0 (T R) (vary ((dress A h T f S).symm Ψ).val R d)) 0 := by
  simpa only [line_zero,line_speed] using
    plot_derivative Ψ (Plot.line hg.regular hd 0) (by simpa only [line_zero] using hg) ht

/-- A clock reading from the time coordinate of one chosen event. -/
def event (x : X) (R : Surface) : ℝ := (R x).1

theorem event_line (x : X) (R d : Surface) :
    HasDerivAt (fun z => event x (line R d z)) (d x).1 0 := by
  simpa [event,line_apply] using
    ((hasDerivAt_const (0:ℝ) (R x)).add ((hasDerivAt_id' 0).smul_const (d x))).fst

theorem event_plot (hx : x ∈ S) (hy : Plot S Y r) :
    HasDerivAt (fun z => event x (Y z)) (speed Y r x).1 r :=
  ((hy.apply hx).differentiableAt (by simp)).hasDerivAt.fst

/-- Schrödinger transport of solutions along regular paths, including
nonmonotone time readings. -/
theorem Solves.derivative {Ψ : ↥(space A h T f S)}
    (hs : Solves Ψ) (hh : h ≠ 0) (hy : Plot S Y r) (hg : Good f S (Y r))
    (ht : HasDerivAt (fun z => T (Y z)) τ r) :
    HasDerivAt (fun z => Ψ.val (Y z))
      (τ • A.generator h⁻¹ (T (Y r)) (Ψ.val (Y r))) r := by
  have hv : vary ((dress A h T f S).symm Ψ).val (Y r) (speed Y r) = 0 :=
    Solution.annihilate ((solves_iff Ψ).mp hs) hh hg hy.velocity
  simpa only [hv,map_zero,add_zero] using plot_derivative Ψ hy hg ht

theorem Solves.event_derivative {Ψ : ↥(space A h (event x) f S)}
    (hs : Solves Ψ) (hh : h ≠ 0) (hx : x ∈ S)
    (hy : Plot S Y r) (hg : Good f S (Y r)) :
    HasDerivAt (fun z => Ψ.val (Y z))
      ((speed Y r x).1 • A.generator h⁻¹ (event x (Y r)) (Ψ.val (Y r))) r :=
  hs.derivative hh hy hg (event_plot hx hy)

#print axioms plot_derivative
#print axioms line_derivative
#print axioms event_line
#print axioms Solves.derivative
#print axioms Solves.event_derivative

end ADM.Slice.Dressed
