import KernelControlWindows

/-! # Recovery of the regular kernel from separated second variations

Only equicontinuity at the pair being recovered is used. The input
variations may be fixed once the error tolerance has been chosen.
-/
noncomputable section
namespace Wheeler.Region
open TorusSpace TorusSpace.KernelControl Filter
open scoped Topology
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 650000

variable {J : Type} [Fintype J] [DecidableEq J] (B : Region J) (z : B.Config)

private theorem single_pair (v : Fields J) (j : J) (a : R) :
    pairing v (Pi.single j a) = avg (v j * a) := by
  rw [pairing_def, Finset.sum_eq_single j, Pi.single_eq_same]
  · intro k _ hk
    rw [Pi.single_eq_of_ne hk, mul_zero, map_zero]
  · simp

omit [Fintype J] in
private theorem disjoint_single (i j : J) {f g : R} (he : f * g = 0) :
    Separated (Pi.single j g) (Pi.single i f) := by
  intro a b
  by_cases h : a = j
  · subst a
    by_cases l : b = i
    · subst b
      rw [Pi.single_eq_same,Pi.single_eq_same,mul_comm,he]
    · rw [Pi.single_eq_of_ne l,mul_zero]
  · rw [Pi.single_eq_of_ne h,zero_mul]

/-- Component kernel with the spatial arguments bundled. -/
def entry (F : Poly B.Form) (i j : J) (p : Point × Point) :=
  B.mixedKernel z F p.1 i p.2 j

theorem entry_continuous (F : Poly B.Form) (i j : J) :
    Continuous (B.entry z F i j) := (B.kernel_smooth z F i j).continuous

private theorem entry_representatives (F : Poly B.Form) (i j : J) (x y x' y' : Point)
    (hx : ∀ r : R, eval x' r = eval x r) (hy : ∀ r : R, eval y' r = eval y r) :
    B.entry z F i j (x',y') = B.entry z F i j (x,y) := by
  change eval y' (B.mixedRow z F x' i j) = _
  rw [hy]
  change B.mixedKernel z F x' i y j = B.mixedKernel z F x i y j
  rw [B.kernel_symmetric z F x',B.kernel_symmetric z F x]
  exact hx _

private theorem test_bound (F : Poly B.Form) (i j : J)
    {f g : R} (hf : ∀ a, 0 ≤ eval a f) (hfu : avg f = 1)
    (hg : ∀ b, 0 ≤ eval b g) (hgu : avg g = 1) (he : f * g = 0)
    (c δ : ℝ) (h : ∀ a b, eval a f ≠ 0 → eval b g ≠ 0 →
      |B.entry z F i j (a,b) - c| ≤ δ) :
    |pairing (B.calculus.secondMap z F (Pi.single j g)) (Pi.single i f) - c| ≤ δ := by
  rw [B.second_separated z F (disjoint_single i j he),single_pair]
  refine mean_bound hf hfu _ _ _ (fun a ha => ?_)
  rw [← B.row_action, single_pair]
  exact mean_bound hg hgu _ _ _ (fun b hb => h a b ha hb)

/-- Distributional convergence off contact, plus a common modulus at
one spatial pair, determines the kernel right at that pair, including
on the diagonal. This does not assume convergence of any kernel values. -/
theorem entry_tendsto {F : ℕ → Poly B.Form} {G : Poly B.Form}
    (h : ∀ v w : Fields J, Separated v w →
      Tendsto (fun n => pairing (B.calculus.secondMap z (F n) v) w)
        atTop (𝓝 (pairing (B.calculus.secondMap z G v) w)))
    (i j : J) (p : Point × Point) (he : EquicontinuousAt (fun n => B.entry z (F n) i j) p) :
    Tendsto (fun n => B.entry z (F n) i j p) atTop (𝓝 (B.entry z G i j p)) := by
  obtain ⟨x,y⟩ := p
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp : 0 < ε/4 := by positivity
  have hn := Metric.equicontinuousAt_iff_right.mp he (ε/4) hp
  have ht := Metric.tendsto_nhds.mp
    ((B.entry_continuous z G i j).continuousAt (x := (x,y))).tendsto (ε/4) hp
  obtain ⟨f,g,hf,hfu,hg,hgu,hd,hl⟩ := disjoint_windows x y (hn.and ht)
  have a (n : ℕ) := B.test_bound z (F n) i j hf hfu hg hgu hd
    (B.entry z (F n) i j (x,y)) (ε/4) (by
      intro u v hu hv
      obtain ⟨u',v',h',hu',hv'⟩ := hl u v hu hv
      rw [← B.entry_representatives z (F n) i j u v u' v' hu' hv',abs_sub_comm,← Real.dist_eq]
      exact (h'.1 n).le)
  have b := B.test_bound z G i j hf hfu hg hgu hd (B.entry z G i j (x,y)) (ε/4) (by
    intro u v hu hv
    obtain ⟨u',v',h',hu',hv'⟩ := hl u v hu hv
    rw [← B.entry_representatives z G i j u v u' v' hu' hv',← Real.dist_eq]
    exact h'.2.le)
  filter_upwards [Metric.tendsto_nhds.mp (h _ _ (disjoint_single i j hd)) (ε/4) hp] with n hn'
  rw [Real.dist_eq] at hn' ⊢
  have c := abs_le.mp (a n)
  have d := abs_lt.mp hn'
  have e := abs_le.mp b
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

/-- The recovery is stable even if the pair itself moves to p as
the polynomial index tends to infinity. -/
theorem entry_joint {F : ℕ → Poly B.Form} {G : Poly B.Form}
    (h : ∀ v w : Fields J, Separated v w →
      Tendsto (fun n => pairing (B.calculus.secondMap z (F n) v) w)
        atTop (𝓝 (pairing (B.calculus.secondMap z G v) w)))
    (i j : J) (p : Point × Point) (he : EquicontinuousAt (fun n => B.entry z (F n) i j) p) :
    Tendsto (fun q : ℕ × (Point × Point) => B.entry z (F q.1) i j q.2)
      (atTop ×ˢ 𝓝 p) (𝓝 (B.entry z G i j p)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hp := half_pos hε
  have ha := Metric.tendsto_nhds.mp (B.entry_tendsto z h i j p he) (ε/2) hp
  have hb := Metric.equicontinuousAt_iff_right.mp he (ε/2) hp
  filter_upwards [tendsto_fst.eventually ha,tendsto_snd.eventually hb] with q hq hr
  exact lt_of_le_of_lt (dist_triangle _ (B.entry z (F q.1) i j p) _)
    (by rw [dist_comm _ (B.entry z (F q.1) i j p)]
        exact (add_lt_add (hr q.1) hq).trans_eq (add_halves ε))

#print axioms entry_tendsto
#print axioms entry_joint
end Wheeler.Region
