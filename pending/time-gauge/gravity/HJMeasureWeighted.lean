import HJMeasurePoly

/-! # Every polynomial weight gives a vertical vector in the Hilbert graph -/
noncomputable section
namespace ADM.Quantum.HJ.Oscillation
open TorusSpace Wheeler MeasureTheory Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 950000

namespace Majorized

private theorem mode_le (k : ℕ) (x : Point) : |eval x (mode k)| ≤ 1 := by
  rw [mode_eval]
  exact Real.abs_sin_le_one _

theorem tag_val (a : R) : Majorized (fun k z => (region.calculus.value z (tag a k) : ℂ)) := by
  have h := local_avg (smearedVolume a) mode mode_le
  simp only [tag, volume_value, mul_comm a (mode _), mul_assoc]
  simpa only [smearedVolume, map_mul, Region.read_const, read_v] using h

theorem double (u : Interaction) (Λ : ℝ) (N a : R) (p : Wave) :
    Majorized (fun k z =>
      (br (br (H u Λ N) (mult (tag a k))) (mult (tag 1 k)) p).val z) := by
  have he (k : ℕ) (z : Q) :
      N * (a * mode k) * (1 * mode k) * (g z).v =
        mode k * mode k * (N * a * (g z).v) := by ring
  have h := local_avg (smearedVolume (N*a)) (fun k => mode k * mode k) (by
    intro k x
    rw [map_mul, abs_mul]
    exact mul_le_one₀ (mode_le k x) (abs_nonneg _) (mode_le k x))
  simp only [smearedVolume, map_mul, Region.read_const, read_v] at h
  simp only [tag, H_two_comm, volume_value, he]
  exact ((const (3/4)).mul h).mul (fixed p)

private theorem pass (A : Module.End ℂ Wave) (b : L) (p : Wave) (z : Q) :
    (A (mult b p)).val z =
      (br A (mult b) p).val z + (region.calculus.value z b:ℂ) * (A p).val z := by
  rw [br_apply, Submodule.coe_sub, Pi.sub_apply, mult_apply, sub_add_cancel]

theorem applied (u : Interaction) (Λ : ℝ) (N a : R) (p : Wave) :
    Majorized (fun k z => (H u Λ N (probe a p k)).val z) := by
  simp only [probe, pass]
  exact ((double u Λ N a p).add ((tag_val 1).mul (comm u Λ N a p))).add
    ((tag_val a).mul ((comm u Λ N 1 p).add ((tag_val 1).mul (fixed (H u Λ N p)))))

end Majorized

namespace Sampling
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (s : Sampling μ)

theorem strong_of_majorized (f : ℕ → Wave) (p : Wave)
    (hb : Majorized (fun k z => (f k).val z))
    (ht : ∀ z, Tendsto (fun k => (f k).val z) atTop (𝓝 (p.val z))) :
    Tendsto (fun k => s.embed (f k)) atTop (𝓝 (s.embed p)) := by
  obtain ⟨b,hb⟩ := hb
  refine s.dominated f p _ (s.mem (region.realWave b)).norm ?_ ht
  intro k w
  refine (hb k (s.q w)).trans ?_
  change _ ≤ ‖Domain.amp region.calculus.value b (.lit 0) (s.q w)‖
  rw [Domain.amp, Poly.ev_lit, Complex.ofReal_zero, mul_zero, add_zero, Complex.norm_real,
    Real.norm_eq_abs]
  exact le_abs_self _

theorem H_weighted (u : Interaction) (Λ : ℝ) (N a : R) (p : Wave) :
    Tendsto (fun k => s.embed (H u Λ N (probe a p k))) atTop
      (𝓝 (s.embed (residue N a p))) :=
  s.strong_of_majorized _ _ (Majorized.applied u Λ N a p) (H_probe u Λ N a p)

theorem weighted_vertical (u : Interaction) (Λ : ℝ) (N a : R) (p : Wave)
    (G : Set (Lp ℂ 2 μ × Lp ℂ 2 μ))
    (h : ∀ r : Wave, (s.embed r, s.embed (H u Λ N r)) ∈ G) :
    (0, s.embed (residue N a p)) ∈ closure G :=
  mem_closure_of_tendsto ((s.probe_strong a p).prodMk_nhds (s.H_weighted u Λ N a p))
    (Eventually.of_forall fun _ => h _)

#print axioms Majorized.applied
#print axioms strong_of_majorized
#print axioms H_weighted
#print axioms weighted_vertical
end Sampling
end ADM.Quantum.HJ.Oscillation
