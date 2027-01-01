import Everyfield
import Wholeway

/- **Nearly all of each state of a universe with one size and interacting fields is followed until its histories leave a region.**

The universe is the one of `Everyfield`: one size `q 0`, a field `q x.succ` at each of `n` places, any potential `V`, a content with the energy `E`, and a lapse `N`.

**What is proved.** `follow` joins two things. One is `Wholeway.most_steps`. The other is an estimate of the kind that `Fieldwide` proves: the whole of a state and of its slopes for the sizes from `α` to `β` and the fields of at most `r₂` is at most `L` times the whole of the state for the sizes from `α₃` to `β₃` and the fields of at most `r`. Nothing is asked about fields larger than `r₂`. From this estimate come the bound on the momenta and the comparison of the state with itself that `most_steps` needs (`both_conditions`). Then the starts that do not tell time until their history leaves have at most the share `ε` of the weight of those that do. The starts that are counted have sizes from `α₂` to `β₂`, and their histories are followed from `α₁` to `β₁`. The bound `ρ` for the momenta of the good starts depends on `δ` and `ε`, but not on the steps.

**What this does not show.** The estimate is a hypothesis here. When and where a history leaves is not said; for this see `Fieldhistories`. Both are put together in `Allthrough`. -/
namespace Fieldway
open scoped InnerProductSpace
open MeasureTheory Set Topology Function Strongweak Movingwave Historywave Anylaw Anyhistory Anylapse Anyevolution Manystarts Manytones Mostof Mostgood Mostgravity Everyfield Wholeway

variable {n : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The sizes between `α` and `β` and the fields below `r`, without the edges. -/
def room (α β r : ℝ) : Set (Fin (n + 1) → ℝ) := {q | q 0 ∈ Ioo α β ∧ ∀ x : Fin n, |q x.succ| < r}

theorem room_open (α β r : ℝ) : IsOpen (room α β r : Set (Fin (n + 1) → ℝ)) := by
  have e : (room α β r : Set (Fin (n + 1) → ℝ)) = {q | q 0 ∈ Ioo α β} ∩ ⋂ x : Fin n, {q | |q x.succ| < r} := by
    ext q
    simp [room]
  rw [e]
  exact (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_iInter_of_finite fun x => isOpen_lt (continuous_apply x.succ).abs continuous_const)

theorem room_box (α β r : ℝ) : (room α β r : Set (Fin (n + 1) → ℝ)) ⊆ box α β r := fun _ hq => ⟨Ioo_subset_Icc_self hq.1, fun x => (hq.2 x).le⟩

/-- Both conditions of `Mostgood` for a state for which one integral over the sizes from `α₂` to `β₂` and the fields of at most `r` bounds the state and its slopes for all sizes from `α` to `β` and all fields of at most `r₂`. -/
theorem both_conditions {α α₁ α₂ β₂ β₁ β r r₂ L R K : ℝ} (a₂ : α₁ < α₂) (b₂ : β₂ < β₁) (L0 : 0 ≤ L) {B : Set (Fin (n + 1) → ℝ)} (BU : B ⊆ box α β r₂) (near : Metric.cthickening R (box α₁ β₁ (r + 1)) ⊆ B) {Ψ : (Fin (n + 1) → ℝ) → W} {Ψ₁ : Fin (n + 1) → (Fin (n + 1) → ℝ) → W} (cΨ : Continuous Ψ) (cΨ₁ : ∀ i, Continuous (Ψ₁ i))
    (small : ∫ q in box α β r₂, (‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) ≤ L * ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2) :
    ∑ i, ∫ q in Metric.cthickening R (box α₁ β₁ (r + 1)), ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ √L ^ 2 * ∫ q in Metric.cthickening R (box α₁ β₁ (r + 1)), ‖Ψ q‖ ^ 2 ∧ ∫ q in B, ‖Ψ q‖ ^ 2 ≤ L * ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 := by
  have i₀ : IntegrableOn (fun q => ‖Ψ q‖ ^ 2) (box α β r₂) := (by fun_prop : Continuous fun q => ‖Ψ q‖ ^ 2).continuousOn.integrableOn_compact (box_compact α β r₂)
  have c₁ : ∀ i, Continuous fun q => ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 := fun i => ((cΨ₁ i).const_smul _).norm.pow 2
  have i₁ : ∀ i, IntegrableOn (fun q => ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) (box α β r₂) := fun i => (c₁ i).continuousOn.integrableOn_compact (box_compact α β r₂)
  rw [integral_add i₀ (integrable_finset_sum _ fun i _ => i₁ i), integral_finset_sum _ fun i _ => i₁ i] at small
  have p₀ : 0 ≤ ∫ q in box α β r₂, ‖Ψ q‖ ^ 2 := integral_nonneg fun _ => by positivity
  have p₁ : 0 ≤ ∑ i, ∫ q in box α β r₂, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 := Finset.sum_nonneg fun i _ => integral_nonneg fun _ => by positivity
  have inner : (box α₂ β₂ r : Set (Fin (n + 1) → ℝ)) ⊆ box α₁ β₁ (r + 1) := fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, fun x => (hq.2 x).trans (by linarith)⟩
  have thick : (box α₁ β₁ (r + 1) : Set (Fin (n + 1) → ℝ)) ⊆ Metric.cthickening R (box α₁ β₁ (r + 1)) := Metric.self_subset_cthickening _
  have cT : IsCompact (Metric.cthickening R (box α₁ β₁ (r + 1) : Set (Fin (n + 1) → ℝ))) := (box_compact _ _ _).cthickening
  refine ⟨?_, (setIntegral_mono_set i₀ (.of_forall fun q => by positivity) (Filter.Eventually.of_forall BU)).trans (by linarith)⟩
  rw [Real.sq_sqrt L0]
  calc ∑ i, ∫ q in Metric.cthickening R (box α₁ β₁ (r + 1)), ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 ≤ ∑ i, ∫ q in box α β r₂, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => setIntegral_mono_set (i₁ i) (.of_forall fun q => by positivity) (Filter.Eventually.of_forall (near.trans BU))
    _ ≤ L * ∫ q in box α₂ β₂ r, ‖Ψ q‖ ^ 2 := by linarith
    _ ≤ L * ∫ q in Metric.cthickening R (box α₁ β₁ (r + 1)), ‖Ψ q‖ ^ 2 := mul_le_mul_of_nonneg_left (setIntegral_mono_set ((by fun_prop : Continuous fun q => ‖Ψ q‖ ^ 2).continuousOn.integrableOn_compact cT) (.of_forall fun q => by positivity) (Filter.Eventually.of_forall (inner.trans thick))) L0

/-- For a large `K` the spots near the smaller region are in the larger one. -/
theorem spots_inside {α₁ α₂ β₂ β₁ r g K : ℝ} (g0 : 0 < g) (g1 : g ≤ α₂ - α₁) (g2 : g ≤ β₁ - β₂) (g3 : g ≤ 1) (K0 : 0 < K) (hKg : (n + 1) / g ^ 2 ≤ K) : ∀ q ∈ (box α₂ β₂ r : Set (Fin (n + 1) → ℝ)), ∀ a, far (q - a) ≤ Fintype.card (Fin (n + 1)) / K → a ∈ (box α₁ β₁ (r + 1) : Set (Fin (n + 1) → ℝ)) := fun q hq a ha => by
  have t : ∀ i, |q i - a i| ≤ g := fun i => by
    refine abs_le_of_sq_le_sq ?_ g0.le
    have one : (q i - a i) ^ 2 ≤ far (q - a) := Finset.single_le_sum (f := fun i => (q - a) i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    refine one.trans (ha.trans ?_)
    rw [Fintype.card_fin, div_le_iff₀ K0]
    have := (div_le_iff₀ (by positivity : 0 < g ^ 2)).mp hKg
    push_cast
    linarith
  have t0 := abs_le.mp (t 0)
  refine ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, fun x => ?_⟩
  have := abs_le.mp (t x.succ)
  have := abs_le.mp (hq.2 x)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **A start that tells time until its history leaves.** The times `T 0, T 1, …` are steps. For one of these steps the start tells time for the time `T j`. During this time its history stays in `k` with momenta of at most `b`, and it does not do so until the next step. -/
def Follows (V : (Fin (n + 1) → ℝ) → ℝ) (E : (Fin (n + 1) → ℝ) → W →L[ℂ] W) (N : (Fin (n + 1) → ℝ) → ℝ) (α β : ℝ) (k₀ k : Set (Fin (n + 1) → ℝ)) (M₀ : Fin (n + 1) → Fin (n + 1) → ℂ) (ρ δ b R η : ℝ) (J : ℕ) (T : ℕ → ℝ)
    (q p : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → ℝ) (M : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → Fin (n + 1) → Fin (n + 1) → ℂ) (c : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℂ) (A : ℕ → (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) → ℝ → ℝ) (K : ℝ) (Ψ : (Fin (n + 1) → ℝ) → W) (z : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ)) : Prop :=
  ∑ i, z.2 i ^ 2 ≤ ρ ^ 2 ∧ ∃ j ≤ J, Tells V E N α β k₀ M₀ δ (T j) R η (q j) (p j) (M j) (c j) (A j) K Ψ z ∧ z ∈ Lasts (timed V E N) (T j) k b ∧ (j < J → z ∉ Lasts (timed V E N) (T (j + 1)) k b)

/-- **Nearly all of each state tells time until its history leaves the region**, if the state and its slopes for all sizes and for fields of at most `r₂` are bounded by the state for some sizes and fields. -/
theorem follow [CompleteSpace W] {V : (Fin (n + 1) → ℝ) → ℝ} {E : (Fin (n + 1) → ℝ) → W →L[ℂ] W} {N : (Fin (n + 1) → ℝ) → ℝ} {m : ℕ} (many : 3 * (n + 1) ≤ 2 * m) (sV : ContDiff ℝ (m + 3 : ℕ) V) (sE : ContDiff ℝ (m + 1 : ℕ) E) (sN : ContDiff ℝ (m + 3 : ℕ) N) (self : ∀ q u v, ⟪E q u, v⟫_ℂ = ⟪u, E q v⟫_ℂ)
    {α α₁ α₂ α₃ β₃ β₂ β₁ β r r' r₂ L Kₑ : ℝ} (a₁ : α < α₁) (a₂ : α₁ ≤ α₂) (a₃ : α₂ < α₃) (b₃ : β₃ < β₂) (b₂ : β₂ ≤ β₁) (b₁ : β₁ < β) (rr : r + 1 ≤ r') (rr' : r' < r₂) (L0 : 0 ≤ L) {M₀ : Fin (n + 1) → Fin (n + 1) → ℂ} (even₀ : ∀ i j, M₀ i j = M₀ j i) (wide : ∀ x : Fin (n + 1) → ℝ, x ≠ 0 → 0 < ∑ i, ∑ j, x i * (M₀ i j).im * x j)
    (State : ℝ → ((Fin (n + 1) → ℝ) → W) → (Fin (n + 1) → (Fin (n + 1) → ℝ) → W) → (Fin (n + 1) → Fin (n + 1) → (Fin (n + 1) → ℝ) → W) → Prop)
    (solves : ∀ K Ψ Ψ₁ Ψ₂, State K Ψ Ψ₁ Ψ₂ → Solves univ K metric (fun _ _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ => 0) V E Ψ Ψ₁ Ψ₂)
    (near : ∀ K, Kₑ ≤ K → ∀ Ψ Ψ₁ Ψ₂, State K Ψ Ψ₁ Ψ₂ → ∫ q in box α β r₂, (‖Ψ q‖ ^ 2 + ∑ i, ‖(K : ℂ)⁻¹ • Ψ₁ i q‖ ^ 2) ≤ L * ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2) :
    ∃ R c₀, 0 < R ∧ 0 < c₀ ∧ ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ ρ, 0 < ρ ∧ ∀ (J : ℕ) (T : ℕ → ℝ) (b : ℝ), T 0 = 0 → (∀ j, 0 ≤ T j) → ρ ≤ b → ∃ q p M c A, ∀ η : ℝ, 0 < η → ∃ K₀, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K → ∀ Ψ Ψ₁ Ψ₂, State K Ψ Ψ₁ Ψ₂ → ∀ a₀ b₀ : Fin (n + 1) → ℝ,
      ∃ G : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ G, Follows V E N α β (box α₂ β₂ (r + 1)) (box α₁ β₁ r') M₀ ρ δ b R η J T q p M c A K Ψ (start K R a₀ b₀ x)) ∧ c₀ / (1 + ε) * ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2 ≤ ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) ∧
        ∀ F : Finset ((Fin (n + 1) → ℤ) × (Fin (n + 1) → ℤ)), (∀ x ∈ F, spot K a₀ x.1 ∈ box α₂ β₂ (r + 1) ∧ ¬Follows V E N α β (box α₂ β₂ (r + 1)) (box α₁ β₁ r') M₀ ρ δ b R η J T q p M c A K Ψ (start K R a₀ b₀ x)) → ∑ x ∈ F, heft K R M₀ Ψ (start K R a₀ b₀ x) ≤ ε * ∑ x ∈ G, heft K R M₀ Ψ (start K R a₀ b₀ x) := by
  have sub : (box α₂ β₂ (r + 1) : Set (Fin (n + 1) → ℝ)) ⊆ box α₁ β₁ r' := fun q hq => ⟨⟨a₂.trans hq.1.1, hq.1.2.trans b₂⟩, fun x => (hq.2 x).trans rr⟩
  have within : (box α₁ β₁ r' : Set (Fin (n + 1) → ℝ)) ⊆ room α β r₂ := fun q hq => ⟨⟨a₁.trans_le hq.1.1, hq.1.2.trans_lt b₁⟩, fun x => (hq.2 x).trans_lt rr'⟩
  obtain ⟨R, B, c₀, R0, cB, BU, near', c0, h⟩ := most_steps (C := fun _ : Unit => law V E) (N := fun _ => N) (room_open α β r₂) (by simpa using many) (fun _ => weak_smooth (room_open α β r₂) (law_fine sV sE _)) (fun _ q _ u v => self q u v) (fun _ => sN.contDiffOn) (box_compact α₂ β₂ (r + 1)) (box_compact α₁ β₁ r') sub within even₀ wide
  refine ⟨R, c₀, R0, c0, fun δ ε δ0 ε0 => ?_⟩
  obtain ⟨ρ, ρ0, h⟩ := h (√L) δ (ε * c₀ / ((1 + ε) * (L + 1))) δ0 (by positivity)
  refine ⟨ρ, ρ0, fun J T b T0 Tn hb => ?_⟩
  obtain ⟨q, p, M, c, A, fam, h⟩ := h J T b T0 Tn hb
  refine ⟨q, p, M, c, A, fun η η0 => ?_⟩
  obtain ⟨K₀, K1, h⟩ := h η η0
  obtain ⟨g, hg⟩ : ∃ g, g = min (min (α₃ - α₂) (β₂ - β₃)) 1 := ⟨_, rfl⟩
  have g0 : 0 < g := by rw [hg]; exact lt_min (lt_min (by linarith) (by linarith)) one_pos
  have g1 : g ≤ α₃ - α₂ := by rw [hg]; exact (min_le_left _ _).trans (min_le_left _ _)
  have g2 : g ≤ β₂ - β₃ := by rw [hg]; exact (min_le_left _ _).trans (min_le_right _ _)
  have g3 : g ≤ 1 := by rw [hg]; exact min_le_right _ _
  refine ⟨max K₀ (max Kₑ ((n + 1) / g ^ 2)), K1.trans (le_max_left _ _), fun K hK Ψ Ψ₁ Ψ₂ st a₀ b₀ => ?_⟩
  have hK₀ : K₀ ≤ K := (le_max_left _ _).trans hK
  have hKₑ : Kₑ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hKg : (n + 1) / g ^ 2 ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have K0 : 0 < K := by linarith
  have so := solves K Ψ Ψ₁ Ψ₂ st
  have cΨ : Continuous Ψ := continuousOn_univ.mp so.cont
  have cΨ₁ : ∀ i, Continuous (Ψ₁ i) := fun i => continuousOn_univ.mp (so.cont₁ i)
  obtain ⟨hP, hΛ⟩ := both_conditions a₃ b₃ L0 (BU.trans (room_box α β r₂)) near' cΨ cΨ₁ (near K hKₑ Ψ Ψ₁ Ψ₂ st)
  have ob : Obeys (law V E) K B Ψ := strong_weak isOpen_univ cB (subset_univ B) (law_fine (m := m) sV sE univ).fit so
  obtain ⟨h₁, h₂⟩ := h K hK₀ Ψ Ψ₁ cΨ.continuousOn (fun i => (cΨ₁ i).continuousOn) (fun i q _ => so.slope i q (mem_univ q)) (fun _ => ob) hP a₀ b₀
  have is : ∀ z, Followed (fun _ : Unit => law V E) (fun _ => N) (box α₂ β₂ (r + 1)) (box α₁ β₁ r') ρ δ b η J T q (fun j => answer K R (q j) (p j) (M j) (c j) (A j) Ψ) z → Follows V E N α β (box α₂ β₂ (r + 1)) (box α₁ β₁ r') M₀ ρ δ b R η J T q p M c A K Ψ z := fun z ⟨near, j, hj, lasts, follows, top⟩ => by
    obtain ⟨mo, go, tu⟩ := (fam j).1 z ⟨near, lasts⟩
    obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := (fam j).2 z ⟨near, lasts⟩
    simp only [Fintype.sum_unique] at follows
    exact ⟨near.2.1, j, hj, ⟨near.1, by rw [← law_ham V E]; exact near.2.2 (), mo, ⟨e₁, e₂⟩, tu.trans (BU.trans fun _ h => h.1), go, ⟨e₃, e₄, e₅⟩, follows⟩, lasts, top⟩
  obtain ⟨G, hG, sum⟩ := h₂ (box α₃ β₃ r) (box_compact _ _ _) (spots_inside g0 g1 g2 g3 K0 hKg)
  have q0 : 0 ≤ ∫ q in box α₃ β₃ r, ‖Ψ q‖ ^ 2 := integral_nonneg fun _ => by positivity
  exact ⟨G, fun x hx => is _ (hG x hx), (shares (f := 0) c0 ε0 L0 q0 hΛ (by simpa using h₁ ∅ (by simp)) sum).1,
    fun F hF => (shares c0 ε0 L0 q0 hΛ (h₁ F fun x hx => ⟨(hF x hx).1, fun b => (hF x hx).2 (is _ b)⟩) sum).2⟩

#print axioms room_open
#print axioms room_box
#print axioms both_conditions
#print axioms spots_inside
#print axioms follow
end Fieldway
