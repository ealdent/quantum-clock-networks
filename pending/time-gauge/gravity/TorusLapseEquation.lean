import TorusLapseInverse

/-! # The metric gauge on the infinite TT slice for small variable coefficients -/
noncomputable section
namespace ADM.Quantum.TorusLapse
open TorusSpace Filter
open LocalHessian (sine cosine)
open LatticeTT (Lattice freqSq tensor removed radial)
open LatticeLift (div_add tensor_trace tensor_div)
open LatticeChart
open LatticeGauge (strain strain_entry)
open LatticeAtlas (Free)
open scoped Topology
set_option synthInstance.maxHeartbeats 270000
set_option synthInstance.maxSize 2560
set_option maxHeartbeats 930000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def error (h Z : Mat E) : Data E →+ Mat E where
  toFun u s := u.1 s • Z s + lie chart (u.2 s) (h s)
  map_zero' := by
    funext s i j
    simp [lie]
  map_add' u v := by
    funext s i j
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul,lie,map_add,add_mul,mul_add,
      Finset.sum_add_distrib]
    abel

def equation (h Y Z : Mat E) (u : Data E) : RHS E :=
  LatticeChart.linear (flatPart u + Y + error h Z u)

variable {h Y Z : Mat E} {ε a b : ℝ} {u : Data E}

theorem error_cost (hh : Mcost h ε)
    (hd : ∀ l i j, Cost (fun s => chart.d l (h s i j)) ε)
    (hz : Mcost Z ε) (hu : Budget u a) : Mcost (error h Z u) (10*a*ε) := by
  intro i j
  have he : Cost (fun s => lie chart (u.2 s) (h s) i j)
      (3 * (a*ε + ε*a + ε*a)) := by
    unfold lie
    exact Fits.entries (F := fun s k => u.2 s k * chart.d k (h s i j) +
      h s k j * chart.d i (u.2 s k) + h s i k * chart.d j (u.2 s k))
      fun k => (((hu.shift k).mul (hd k i j)).add ((hh k j).mul (hu.der i k))).add
        ((hh i k).mul (hu.der j k))
  exact ((hu.scalar.mul (hz i j)).add he).mono (le_of_eq (by ring))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem equation_diff (h Y Z : Mat E) (u v : Data E) :
    equation h Y Z (u+v) - equation h Y Z u - projection v = LatticeChart.linear (error h Z v) := by
  change _ - _ - LatticeChart.linear (flatPart v) = _
  simp only [equation,map_add]
  abel

/-- The input Y controls the solution size. Only the coefficients
h, its first spatial derivatives, and Z must be small for existence. -/
theorem solve_data (hb : 0 < b) (hs : ε ≤ 1/1000)
    (hh : Mcost h ε) (hd : ∀ l i j, Cost (fun s => chart.d l (h s i j)) ε)
    (hy : Mcost Y b) (hz : Mcost Z ε) :
    ∃ u : Data E, Budget u (96*b) ∧ equation h Y Z u = 0 := by
  have h0 : Source (equation h Y Z 0) (48*b/16) := by
    rw [equation,map_zero,map_zero,zero_add,add_zero,show 48*b/16 = 3*b by ring]
    exact source_of_cost hy
  have he := iterate (equation h Y Z) (M := 48*b) (by positivity) h0
  rw [show 96*b = 2*(48*b) by ring]
  apply he
  intro x v a hv
  rw [equation_diff]
  apply (source_of_cost (error_cost hh hd hz hv)).mono
  have ha := hv.scalar.nonneg
  nlinarith [mul_le_mul_of_nonneg_left hs ha]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem free_of_equation (sh : ∀ s, Sym (h s)) (sy : ∀ s, Sym (Y s))
    (sz : ∀ s, Sym (Z s)) (he : equation h Y Z u = 0) (s : E) :
    Free (u.1 s • (delta : Tensor R) + lie chart (u.2 s) delta + Y s +
      u.1 s • Z s + lie chart (u.2 s) (h s)) := by
  rw [add_assoc (_ + _ + Y s)]
  refine ⟨?_,congrFun (congrArg Prod.fst he) s,?_⟩
  · have ds : Sym (delta : Tensor R) := by intro i j; simp [delta,eq_comm]
    have sm {A : Tensor R} (ha : Sym A) : Sym (u.1 s • A) :=
      fun i j => congrArg (u.1 s • ·) (ha i j)
    exact LatticeLift.sym_plus
      (LatticeLift.sym_plus (LatticeLift.sym_plus (sm ds) (lie_sym _ _ _ ds)) (sy s))
      (LatticeLift.sym_plus (sm (sz s)) (lie_sym _ _ _ (sh s)))
  · funext j
    exact congrFun (congrFun (congrArg Prod.snd he) j) s

theorem solve_bound (hb : 0 < b) (hs : ε ≤ 1/1000)
    (hh : Mcost h ε) (hd : ∀ l i j, Cost (fun s => chart.d l (h s i j)) ε)
    (hy : Mcost Y b) (hz : Mcost Z ε)
    (sh : ∀ s, Sym (h s)) (sy : ∀ s, Sym (Y s)) (sz : ∀ s, Sym (Z s)) :
    ∃ (f : Family E) (X : E → Vec R), Bounded f X (96*b) ∧
      ∀ s, Free (f s • (delta : Tensor R) + lie chart (X s) delta + Y s +
        f s • Z s + lie chart (X s) (h s)) := by
  obtain ⟨u,hu,he⟩ := solve_data hb hs hh hd hy hz
  exact ⟨u.1,u.2,hu,free_of_equation sh sy sz he⟩

theorem solve (he : 0 < ε) (hs : ε ≤ 1/1000)
    (hh : Mcost h ε) (hd : ∀ l i j, Cost (fun s => chart.d l (h s i j)) ε)
    (hy : Mcost Y ε) (hz : Mcost Z ε)
    (sh : ∀ s, Sym (h s)) (sy : ∀ s, Sym (Y s)) (sz : ∀ s, Sym (Z s)) :
    ∃ (f : Family E) (X : E → Vec R), Bounded f X (96*ε) ∧
      ∀ s, Free (f s • (delta : Tensor R) + lie chart (X s) delta + Y s +
        f s • Z s + lie chart (X s) (h s)) :=
  solve_bound he hs hh hd hy hz sh sy sz

#print axioms error_cost
#print axioms solve_bound
#print axioms solve
end ADM.Quantum.TorusLapse
