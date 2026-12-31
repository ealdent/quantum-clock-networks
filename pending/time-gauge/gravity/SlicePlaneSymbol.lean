import SlicePlaneSymbolLine

/-! # Plane averages of the actual clipped spatial metric -/
noncomputable section
namespace ADM.Slice.NeutralPoint
open Quantum Filter Set MeasureTheory
open scoped Topology Real
open TorusSpace (R Point eval axis avg chart translate eval_translate
  stokes smooth periodic firstMoment d_firstMoment firstMoment_second scalar_of_d_zero
  hasDerivAt_axis)
open TorusAtlas (Atlas)
open TorusAtlas.Clip (Window Labels)
open AntiWick.Infinite.Packet (circle)
set_option synthInstance.maxHeartbeats 280000
set_option synthInstance.maxSize 3550
set_option maxHeartbeats 1200000
variable {s c a : ℝ} {u : Atlas s c}

/-- The flux of a divergence-free column through a coordinate plane is
independent of the remaining coordinate. No spectral cutoff is needed. -/
theorem transverse_plane {q : Tensor R} (hd : divT chart q = 0)
    {i j l : I} (h : ∀ m : I, m = i ∨ m = j ∨ m = l) (k : I) :
    lineMean j (lineMean l (q i k)) = algebraMap ℝ R (avg (q i k)) := by
  have he : ∑ m : I, lineMean j (lineMean l (chart.d m (q m k))) = 0 := by
    rw [← map_sum,← map_sum]
    change lineMean j (lineMean l (divT chart q k)) = 0
    rw [hd,Pi.zero_apply,map_zero,map_zero]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
    intro m _ hn
    rcases (h m).resolve_left hn with rfl|rfl
    · rw [← d_lineMean,lineMean_d]
    · rw [lineMean_d,map_zero])] at he
  have hc (m : I) : chart.d m (lineMean j (lineMean l (q i k))) = 0 := by
    rcases h m with rfl|rfl|rfl
    · rw [d_lineMean,d_lineMean,he]
    · rw [d_lineMean,lineMean_d]
    · rw [d_lineMean,d_lineMean,lineMean_d,map_zero]
  rw [scalar_of_d_zero _ hc,avg_lineMean,avg_lineMean]

theorem atlas_transverse (u : Atlas s c) (d : TorusAtlas.State) :
    divT chart (u.q d) = 0 := by
  have hd (i k : I) : chart.d i ((delta : Tensor R) i k) = 0 := by
    unfold delta
    split <;> simp [Derivation.map_one_eq_zero]
  rw [u.physical_metric]
  funext k
  simp only [divT,Pi.smul_apply,Pi.add_apply,Derivation.map_smul,map_add,hd,zero_add,
    ← Finset.smul_sum,Pi.zero_apply]
  change Real.exp (2*d.1) • (divT chart (u.X d) k) = (0 : R)
  rw [(u.freeX d).div,Pi.zero_apply,smul_zero]

variable (β : ScaleTT.Frame) (ρ : TorusQuantum.Width) (w : Window u a) (h t : ℝ)

theorem plane_row (x : Point) {i j l : I}
    (he : ∀ m : I, m = i ∨ m = j ∨ m = l) (k : I) :
    circle j (circle l (value β ρ w h t x i k)) = mean β ρ w h t i k := by
  let q := fun z => SymbolMetric.metric β ρ w h t z i k
  have hq : Equivariant q := by
    intro m τ z
    exact congrArg (fun Q : Tensor R => Q i k) (metric_turn β ρ w h t m τ z)
  change circle j (circle l (fun z => eval x (q z))) = _
  rw [circle_eval l hq x,circle_eval j (hq.line l) x]
  funext z
  change eval x (lineMean j (lineMean l (SymbolMetric.metric β ρ w h t z i k))) = _
  have hd : divT chart (SymbolMetric.metric β ρ w h t z) = 0 := atlas_transverse u _
  rw [transverse_plane hd he k,AlgHom.commutes]
  rfl

/-- Average only the two translations tangent to the plane of constant
coordinate zero, at any fixed basepoint of that plane. -/
theorem plane (x : Point) :
    circle 1 (circle 2 (value β ρ w h t x 0 1)) = mean β ρ w h t 0 1 :=
  plane_row β ρ w h t x (by intro m; fin_cases m <;> simp) 1

/-- A version evaluated directly in the marked spatial coordinates. Both
integration variables leave the first coordinate of the basepoint fixed. -/
theorem plane_spatial (x : Point) (z : Labels) :
    (2*π)⁻¹ * (∫ p in 0..2*π, (2*π)⁻¹ * ∫ q in 0..2*π,
        value β ρ w h t (x + p • axis 1 + q • axis 2) 0 1 z) = mean β ρ w h t 0 1 z := by
  have hd : divT chart (SymbolMetric.metric β ρ w h t z) = 0 := atlas_transverse u _
  have he : ∀ m : I, m = 0 ∨ m = 1 ∨ m = 2 := by intro m; fin_cases m <;> simp
  have hq := congrArg (eval x) (transverse_plane hd he 1)
  simp only [eval_lineMean,AlgHom.commutes] at hq
  exact hq

theorem plane_continuous (x : Point) :
    Continuous (circle 1 (circle 2 (value β ρ w h t x 0 1))) := by
  rw [plane]
  exact mean_cont _ _ _ _ _ _ _

#print axioms transverse_plane
#print axioms atlas_transverse
#print axioms plane_row
#print axioms plane
#print axioms plane_spatial
#print axioms plane_continuous
end ADM.Slice.NeutralPoint
