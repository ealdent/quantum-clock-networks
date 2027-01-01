import ClockFlow.TubeLab

/-! Any compact portion of the path has a positive minimum aperture.
Strong additivity joins arbitrarily small null intervals. -/
noncomputable section
namespace ClockFlow.Lab
open Set Wedge Rays Tube
variable {A : Type*} [Monoid A] {M : ℝ → ℝ → Set A}
  {S : Set A} {a b c d x y u v l : ℝ}

def SweepView (M : ℝ → ℝ → Set A) (S : Set A) (a b c d : ℝ) :=
  ∃ r : ℝ, 0 < r ∧ ∀ u v, 0 ≤ u → 0 ≤ v → u < r → v < r →
    Solid (Sees M S u v) a b (c-u) (d-v)

variable {T : Type*} [LinearOrder T] [TopologicalSpace T] [PreconnectedSpace T] [CompactSpace T]
    {L B R H : T → ℝ}

theorem aperture (p : Detect M) (o : Order M) (t : Sweep L B R H)
    (lab : ∀ i, room M (L i) (B i) (R i) (H i) ⊆ alg S)
    (i : T) (first : ∀ j, i ≤ j) (j : T) :
    SweepView M S (L i) (B i) (R j) (H j) := by
  have g : Continuous (fun x => min (R x-L x) (H x-B x)) :=
    (t.endX.sub t.startX).min (t.endY.sub t.startY)
  obtain ⟨w,_,h⟩ := isCompact_univ.exists_isMinOn ⟨i,mem_univ _⟩ g.continuousOn
  refine ⟨_,lt_min (sub_pos.mpr (t.ax w)) (sub_pos.mpr (t.by' w)),?_⟩
  intro u v a b r s
  refine travel p o a b t ?_ ?_ lab i first j
  · intro x
    exact (lt_sub_iff_add_lt'.mp (lt_min_iff.mp (r.trans_le (h (mem_univ x)))).1)
  intro x
  exact (lt_sub_iff_add_lt'.mp (lt_min_iff.mp (s.trans_le (h (mem_univ x)))).2)

/-- Abstract interval addition for an inclusion test. -/
def Join (P : ℝ → ℝ → Prop) :=
  ∀ a b c, a < b → b < c → P a b → P b c → P a c

theorem cover {P : ℝ → ℝ → Prop} (j : Join P) (h : a < b) (e : 0 < l)
    (t : ∀ x y, a ≤ x → x < y → y ≤ b → y-x < l → P x y) : P a b := by
  obtain ⟨n,m⟩ := exists_nat_gt ((b-a)/l)
  have g : 0 < (n:ℝ) := (div_pos (sub_pos.mpr h) e).trans m
  let d := (b-a)/n
  have p : 0 < d := div_pos (sub_pos.mpr h) g
  have q : d < l := (div_lt_iff₀ g).mpr (by rw [mul_comm]; exact (div_lt_iff₀ e).mp m)
  have z : a+n*d=b := by unfold d; rw [mul_div_cancel₀ _ g.ne',add_sub_cancel]
  have y (k : ℕ) (u : 0 < k) (v : k ≤ n) : P a (a+k*d) := by
    induction k with
    | zero => omega
    | succ k ih =>
      have w : a+(k+1:ℕ)*d ≤ b := by
        have l : ((k+1:ℕ):ℝ) ≤ n := by exact_mod_cast v
        nlinarith
      have c : a+k*d < a+(k+1:ℕ)*d := by push_cast; linarith
      have r := t _ _ (le_add_of_nonneg_right (by positivity)) c w (by push_cast; linarith)
      by_cases k' : k=0
      · simpa [k'] using r
      have x : 0 < (k:ℝ) := by positivity
      exact j _ _ _ (by nlinarith) c (ih (by omega) (by omega)) r
  simpa only [z] using y n (by exact_mod_cast g) le_rfl

end ClockFlow.Lab
