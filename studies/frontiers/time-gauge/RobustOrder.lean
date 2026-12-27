import Frontiers.time_gauge.order.Emerge

/-!
Betweenness from noisy scores. A table consists of scalar block contents, one
for each ordered pair of labels. We impose no probabilistic error model.
The decoder below does not receive a Hamiltonian, the times, or a calibration.
-/
namespace ReadingOrder
open Emerge Matrix Filter Topology Set
variable {K : Type*}

def Fits (ε : ℝ) (data target : K → K → ℝ) : Prop :=
  ∀ i j, |data i j - target i j| ≤ ε

def Middle (data : K → K → ℝ) (i j k : K) : Prop :=
  i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ data i j < data i k ∧ data j k < data i k

/-- A sufficient comparison margin. Equal shorter sides are allowed. -/
def Margin (ε : ℝ) (d : K → K → ℝ) : Prop :=
  ∀ i j k l, d i j < d k l → d i j + 2 * ε < d k l

theorem finite_margin [Finite K] (d : K → K → ℝ) : ∃ ε > 0, Margin ε d := by
  have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, Margin ε d := by
    unfold Margin
    refine eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_all.mpr fun k => eventually_all.mpr fun l => ?_
    by_cases e : d i j < d k l
    · filter_upwards [(eventually_lt_nhds (show 0 < (d k l - d i j) / 2 by
        linarith)).filter_mono nhdsWithin_le_nhds] with ε hε
      exact fun _ => by linarith
    · exact Eventually.of_forall fun _ f => (e f).elim
  exact (Filter.Eventually.and (show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin) h).exists

theorem compare {ε : ℝ} {d q : K → K → ℝ} (margin : Margin ε d) (fit : Fits ε q d)
    {i j k l : K} (h : d i j < d k l) : q i j < q k l := by
  linarith [(abs_le.mp (fit i j)).2, (abs_le.mp (fit k l)).1, margin i j k l h]

/-- Perturbations may break symmetry and all ties. They still recover strict
betweenness, since the longest side of any distinct triple is unique. -/
theorem recover {ε : ℝ} {t : K → ℝ} (ht : Function.Injective t)
    {d q : K → K → ℝ} (margin : Margin ε d) (fit : Fits ε q d)
    (ord : ∀ i j k l, d i j < d k l ↔ |t i - t j| < |t k - t l|) (i j k : K) :
    Middle q i j k ↔ Order.Btw t i j k := by
  constructor
  · rintro ⟨ij, jk, ik, a, b⟩
    have x := ht.ne ij
    have y := ht.ne jk
    have z := ht.ne ik
    have k₁ : |t i - t j| ≤ |t i - t k| :=
      le_of_not_gt fun e => (not_lt_of_ge (le_of_lt (compare margin fit
        ((ord i k i j).mpr e)))) a
    have k₂ : |t j - t k| ≤ |t i - t k| :=
      le_of_not_gt fun e => (not_lt_of_ge (le_of_lt (compare margin fit
        ((ord i k j k).mpr e)))) b
    rcases lt_or_gt_of_ne z with z | z
    · rw [abs_of_neg (sub_neg.mpr z)] at k₁ k₂
      have le₁ := (abs_le.mp k₁).1
      have le₂ := (abs_le.mp k₂).1
      exact Or.inl ⟨lt_of_le_of_ne (by linarith) x, lt_of_le_of_ne (by linarith) y⟩
    · rw [abs_of_pos (sub_pos.mpr z)] at k₁ k₂
      have le₁ := (abs_le.mp k₁).2
      have le₂ := (abs_le.mp k₂).2
      exact Or.inr ⟨lt_of_le_of_ne (by linarith) y.symm, lt_of_le_of_ne (by linarith) x.symm⟩
  · intro middle
    obtain ⟨a,b⟩ := (Order.btw_iff _ _ _ _).mp middle
    refine ⟨?_, ?_, ?_, compare margin fit ((ord i j i k).mpr a),
      compare margin fit ((ord j k i k).mpr b)⟩
    · rintro rfl; exact lt_irrefl _ b
    · rintro rfl; exact lt_irrefl _ a
    · rintro rfl; simp at a; exact (abs_nonneg _).not_gt a

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
variable {X : Matrix (m × n) (m × n) ℂ}

noncomputable def score (h : X.IsHermitian) (t : K → ℝ) (i j : K) : ℝ :=
  gap (law h (t i) * (law h (t j))⁻¹)

theorem robust_order (h : X.IsHermitian) (inter : ¬ NoInteraction X) :
    ∃ T > 0, ∀ {K : Type*} [Finite K] (t : K → ℝ), Function.Injective t →
      (∀ k, t k ∈ Icc 0 T) → ∃ ε > 0, ∀ data, Fits ε data (score h t) →
        ∀ i j k, Middle data i j k ↔ Order.Btw t i j k := by
  obtain ⟨T, hT, grow⟩ := gap_grows inter
  refine ⟨T,hT,?_⟩
  intro K _ t inj range
  have mem : ∀ i j, |t i - t j| ∈ Icc 0 T := fun i j =>
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(range i).1, (range j).2],
      by linarith [(range j).1, (range i).2]⟩⟩
  obtain ⟨ε, hε, margin⟩ := finite_margin (score h t)
  refine ⟨ε, hε, fun _ fit => recover inj margin fit ?_⟩
  intro i j k l
  simp only [score, gap_law]
  exact grow.lt_iff_lt (mem i j) (mem k l)


/-- The exact three-label problem. The label a is the proposed middle.
The two equal short sides have value s and the long side has value l. -/
def triangle (z s l : ℝ) (a i j : Fin 3) : ℝ :=
  if i = j then z else if i = a ∨ j = a then s else l

/-- No side information about the labelling is given to the decoder. -/
def Decodable (ε z s l : ℝ) : Prop :=
  ∃ D : (Fin 3 → Fin 3 → ℝ) → Fin 3 → Prop, ∀ a q,
    Fits ε q (triangle z s l a) → ∀ j, D q j ↔ j = a

theorem sharp {ε z s l : ℝ} (err : 0 ≤ ε) (ordered : s ≤ l) :
    Decodable ε z s l ↔ s + 2 * ε < l := by
  constructor
  · rintro ⟨D,ok⟩
    by_contra! close
    let q : Fin 3 → Fin 3 → ℝ := fun i j => if i = j then z else (s+l)/2
    have indist : ∀ a, Fits ε q (triangle z s l a) := by
      intro a i j
      by_cases e : i = j
      · simp [q, triangle, e, err]
      simp only [q, triangle, if_neg e]
      split <;> rw [abs_le] <;> constructor <;> linarith
    have : (0 : Fin 3) = 1 := (ok 1 q (indist 1) 0).mp ((ok 0 q (indist 0) 0).mpr rfl)
    exact absurd this (by decide)
  · intro separate
    refine ⟨fun q j => ∀ k, j ≠ k → q j k < (s + l) / 2, ?_⟩
    intro a q fit j
    constructor
    · intro winner
      by_contra ne
      have : ∃ k : Fin 3, j ≠ k ∧ k ≠ a := by
        fin_cases a <;> fin_cases j <;> decide
      obtain ⟨k,jk,ka⟩ := this
      have hlow := (abs_le.mp (fit j k)).1
      rw [triangle, if_neg jk, if_neg (not_or.mpr ⟨ne, ka⟩)] at hlow
      linarith [winner k jk]
    · rintro rfl k jk
      have hu := (abs_le.mp (fit j k)).2
      rw [triangle, if_neg jk, if_pos (Or.inl rfl)] at hu
      linarith

noncomputable def profile (X : Matrix (m × n) (m × n) ℂ) (u : ℝ) :=
  content (turn X u)

/-- Every unknown labelling occurs by permuting a single equally spaced
clock. The table is the actual invariant of its pairwise blocks. -/
theorem equally_spaced (h : X.IsHermitian) {τ : ℝ} (hτ : 0 < τ) (π : Equiv.Perm (Fin 3)) :
    score h (fun i => (π i).val * τ) =
      triangle (profile X 0) (profile X τ) (profile X (2 * τ)) (π.symm 1) := by
  funext i j
  rw [score, gap_law, triangle]
  simp only [show i = j ↔ π i = π j from π.injective.eq_iff.symm,
    show i = π.symm 1 ↔ π i = 1 from (π.apply_eq_iff_eq_symm_apply).symm,
    show j = π.symm 1 ↔ π j = 1 from (π.apply_eq_iff_eq_symm_apply).symm]
  generalize π i = u
  generalize π j = v
  have h : |τ| = τ := abs_of_pos hτ
  fin_cases u <;> fin_cases v <;>
    norm_num [profile, abs_of_neg (show τ - 2*τ < 0 by linarith),
      show 2 * τ - τ = τ by ring, h, abs_mul, show -(τ - 2 * τ) = τ by ring]

theorem middle_realized (h : X.IsHermitian) {τ : ℝ} (hτ : 0 < τ) (a : Fin 3) :
    ∃ π : Equiv.Perm (Fin 3), π a = 1 ∧
      score h (fun i => (π i).val * τ) =
        triangle (profile X 0) (profile X τ) (profile X (2 * τ)) a := by
  refine ⟨Equiv.swap a 1, Equiv.swap_apply_left _ _, ?_⟩
  simp [equally_spaced h hτ]

theorem continuous_profile (X : Matrix (m × n) (m × n) ℂ) : Continuous (profile X) :=
  continuous_iff_continuousAt.mpr fun t =>
    (joint_analytic (fun u => realign (turn X u)) t fun _ _ => entry_analytic X _ _ t).continuousAt

/-- The allowable error depends on the spacing even for a known
interaction. Every positive tolerance fails on some arbitrarily short
equally spaced three-tick window, even for an optimal table decoder. -/
theorem no_uniform_tolerance (inter : ¬ NoInteraction X) {ε B : ℝ} (hε : 0 < ε) (hB : 0 < B) :
    ∃ τ > 0, 2 * τ < B ∧ profile X τ < profile X (2 * τ) ∧
      ¬ Decodable ε (profile X 0) (profile X τ) (profile X (2 * τ)) := by
  obtain ⟨T, pos, grow⟩ := gap_grows inter
  have cont : Continuous (fun t => profile X (2*t) - profile X t) :=
    ((continuous_profile X).comp (continuous_const.mul continuous_id)).sub (continuous_profile X)
  have small : ∀ᶠ t : ℝ in 𝓝 0, profile X (2*t) - profile X t < 2 * ε :=
    cont.continuousAt.eventually (eventually_lt_nhds (by simpa using hε))
  have good : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < min B T / 2 ∧
      profile X (2*t) - profile X t < 2 * ε :=
    (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and
      (((eventually_lt_nhds (half_pos (lt_min hB pos))).and small).filter_mono nhdsWithin_le_nhds)
  obtain ⟨τ, hτ, ht, close⟩ := good.exists
  have ht' : 2 * τ < min B T := by linarith
  obtain ⟨b, t⟩ := lt_min_iff.mp ht'
  have mono : profile X τ < profile X (2 * τ) :=
    grow ⟨hτ.le, by linarith⟩ ⟨by linarith, t.le⟩ (by linarith)
  exact ⟨τ,hτ,b,mono,fun d => by linarith [(sharp hε.le mono.le).mp d]⟩

/-- Error balls of two arrays meet exactly at twice the error budget.
The midpoint is a common observation, including on the boundary. -/
theorem overlap_iff {ε : ℝ} {u v : K → K → ℝ} :
    (∃ q, Fits ε q u ∧ Fits ε q v) ↔ Fits (2 * ε) u v := by
  constructor
  · rintro ⟨q, a, b⟩ i j
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp (a i j)).1, (abs_le.mp (a i j)).2,
      (abs_le.mp (b i j)).1, (abs_le.mp (b i j)).2]
  · intro d
    refine ⟨fun i j => (u i j + v i j) / 2, ?_, ?_⟩ <;>
      intro i j <;> rw [abs_le] <;> constructor <;>
      linarith [(abs_le.mp (d i j)).1,(abs_le.mp (d i j)).2]

/-- A whole schedule is known up to arbitrary relabelling. We demand the
correct ternary relation, so a reversal of all dates is harmless. -/
def Recoverable (ε : ℝ) (d : K → K → ℝ) (t : K → ℝ) : Prop :=
  ∃ D : (K → K → ℝ) → K → K → K → Prop,
    ∀ (π : Equiv.Perm K) q, Fits ε q (fun i j => d (π i) (π j)) →
      ∀ i j k, D q i j k ↔ Order.Btw (t ∘ π) i j k

/-- Exact worst-case criterion, allowing even a decoder that knows the
entire target schedule. It suffices to compare against the original labels. -/
theorem recoverable_iff {ε : ℝ} {d : K → K → ℝ} {t : K → ℝ} :
    Recoverable ε d t ↔ ∀ (σ : Equiv.Perm K),
      Fits (2 * ε) d (fun i j => d (σ i) (σ j)) →
        ∀ i j k, Order.Btw t i j k ↔ Order.Btw (t ∘ σ) i j k := by
  constructor
  · rintro ⟨D,ok⟩ σ close i j k
    obtain ⟨q, hd, hσ⟩ := overlap_iff.mpr close
    exact (ok (Equiv.refl K) q hd i j k).symm.trans (ok σ q hσ i j k)
  · intro sep
    refine ⟨fun q i j k => ∃ π : Equiv.Perm K,
      Fits ε q (fun a b => d (π a) (π b)) ∧ Order.Btw (t ∘ π) i j k, ?_⟩
    intro π q hπ i j k
    refine ⟨?_, fun b => ⟨π,hπ,b⟩⟩
    rintro ⟨ρ,hρ,r⟩
    have close := overlap_iff.mp ⟨q,hπ,hρ⟩
    let σ := π.symm.trans ρ
    have f : Fits (2 * ε) d (fun a b => d (σ a) (σ b)) := by
      intro a b
      simpa [σ] using close (π.symm a) (π.symm b)
    apply (sep σ f (π i) (π j) (π k)).mpr
    simpa [Order.Btw, σ] using r

/-- Scores on every relabelled copy come from the same Hamiltonian.
This one decoder works without knowing the schedule in advance. -/
theorem robust_relabelling (h : X.IsHermitian) (inter : ¬ NoInteraction X) :
    ∃ T > 0, ∀ {K : Type*} [Finite K] (t : K → ℝ), Function.Injective t →
      (∀ k, t k ∈ Icc 0 T) → ∃ ε > 0, Recoverable ε (score h t) t := by
  obtain ⟨T, pos, grow⟩ := gap_grows inter
  refine ⟨T,pos,?_⟩
  intro K _ t inj range
  obtain ⟨ε,hε,m⟩ := finite_margin (score h t)
  refine ⟨ε,hε,Middle,?_⟩
  intro π q fit
  have shifted : Margin ε (score h (t ∘ π)) := fun i j k l => m (π i) (π j) (π k) (π l)
  refine recover (inj.comp π.injective) shifted fit ?_
  have mem : ∀ i j, |t (π i) - t (π j)| ∈ Icc 0 T := fun i j =>
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(range (π i)).1, (range (π j)).2],
      by linarith [(range (π j)).1, (range (π i)).2]⟩⟩
  intro i j k l
  simp only [score, gap_law, Function.comp_apply]
  exact grow.lt_iff_lt (mem i j) (mem k l)

end ReadingOrder
