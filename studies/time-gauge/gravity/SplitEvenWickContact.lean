import SplitEvenWickShift

/-! A sufficient modular separation test for a general displaced pair. -/
noncomputable section
namespace ADM.Split.EvenWick
open SplitLimit SplitWick TorusSpace Finset SplitADM Repeat
open EvenNode (blend DB)
open NodalWick (SafeAt covariance raw_fork)
open scoped BigOperators
set_option synthInstance.maxHeartbeats 260000
set_option synthInstance.maxSize 3500
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {n : ℕ} {d : ℝ}

/-- A displacement is clear when its first coordinate avoids the eleven
residues from minus five through five on the periodic grid. -/
def Clear (n : ℕ) (u : Offset) : Prop :=
  ∀ k : ℤ, -5 ≤ k → k ≤ 5 → (u 0 : ZMod (n+1)) ≠ k

/-- The two endpoints cannot both lie within two axial steps of one site.
The extra offset accounts for either arm of the centered first difference. -/
theorem no_contact {u v : Offset} (hu : Clear n u) (hv : short v) {x y : Site n}
    (hx : Close y x) (hy : Close y (x + rot n u + rot n v)) : False := by
  obtain ⟨a, ha, ha', he⟩ := hx
  obtain ⟨b, hb, hb', hf⟩ := hy
  unfold short at hv
  apply hu (b - a - v 0) (by omega) (by omega)
  simp only [Pi.add_apply, rot, he] at hf
  rw [Int.cast_sub, Int.cast_sub]
  linear_combination hf

/-- A clear displaced pair is exact against any word in one normal stencil. -/
theorem exact_clear_pair {A : Type} [Ring A] [Algebra ℂ A]
    {F : Family (Addr n Slot) A} {t : ℝ} (hc : F.C = Grid.C t)
    {a b : Addr n Slot} {u v : Offset} (hu : Clear n u) (hv : short v)
    (he : b.1 = a.1 + rot n u + rot n v)
    {y : Site n} {m : List (Addr n Slot)} (hm : inside y m) :
    F.Exact [a,b] m := by
  by_cases h : Close y a.1
  · apply F.exact_head
    apply separated hc
    intro c h' f hf hcf
    obtain rfl := List.mem_singleton.mp h'
    exact no_contact hu hv h (by rw [← he, hcf]; exact hm f hf)
  · apply F.exact_left [a] b []
    apply separated hc
    intro c h' f hf hcf
    obtain rfl := List.mem_singleton.mp h'
    exact h (hcf.symm ▸ hm f hf)

/-- Each active word can use a different displacement and short arm. -/
def ClearPair (l : List (Addr n Slot)) : Prop :=
  ∃ (a b : Addr n Slot) (u v : Offset), l = [a,b] ∧ Clear n u ∧ short v ∧
    b.1 = a.1 + rot n u + rot n v

theorem safe_clear_normal (x : Raw n) (d : ℝ) {e k u : E}
    (he : ∀ y, (expand n e y).On ClearPair) (hn : Normal n k u) (f : R) :
    SafeAt (Semi.displaced (Fock n) x d) (.fork (.leaf e) (.leaf (lapse k u f))) := by
  refine ⟨trivial, trivial, ?_⟩
  have pair {s : Site n} {l m : List (Addr n Slot)}
      (hl : ClearPair l) (hm : inside s m) : (Semi.displaced (Fock n) x d).Exact l m := by
    obtain ⟨a, b, u, v, rfl, hu, hv, hs⟩ := hl
    exact exact_clear_pair (covariance x d) hu hv hs hm
  apply exact_grid
  intro y s
  simp only [lapse, expand]
  apply Exact.symm
  apply Exact.left_coeff
  apply Exact.symm
  exact (exact_words (he y) (hn.kinetic s) (fun _ _ hp hq => pair hp hq.inside)).sum_right
    (exact_words (he y) (hn.curvature s) (fun _ _ hp hq => pair hp hq.region))

#print axioms Clear
#print axioms no_contact
#print axioms exact_clear_pair
#print axioms ClearPair
#print axioms safe_clear_normal

end ADM.Split.EvenWick
