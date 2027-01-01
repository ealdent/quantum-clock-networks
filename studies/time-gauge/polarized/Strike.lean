import Reorder

/- **The metric at a sharp instant**, applied to waves whose points all lie on one upright line. A wave is taken away on the other side of the line and is put back on the line. The rules for this hold exactly, up to combinations that no question can see. -/
namespace Strike
open Swaps Mirror Weave Entries Reorder

section triples
variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The second of two waves that are taken away goes past a letter, seen by the first directions. -/
def firstC (s : ℂ) (F : Triple → Triple → E) : Triple → Triple → E := fun i j => (s - 1) • F i j + F (i.1, i.2.2, i.2.1) j

/-- The same, seen by the second directions. -/
def secondC (s : ℂ) (F : Triple → Triple → E) : Triple → Triple → E := fun i j => s • F i j + if j.2.1 = j.2.2 then ∑ m, F i (j.1, m, m) else 0

/-- The two waves that are taken away swap their first directions. -/
def turnFirst (k : ℂ) (F : Triple → Triple → E) : Triple → Triple → E := fun i j => k • F i j + F (i.2.1, i.1, i.2.2) j

/-- They swap their second directions. -/
def turnSecond (k : ℂ) (F : Triple → Triple → E) : Triple → Triple → E := fun i j => k • F i j + F i (j.2.1, j.1, j.2.2)

theorem braid_first (s t : ℂ) (F : Triple → Triple → E) : turnFirst (s - t) (firstB s (firstC t F)) = firstC t (firstB s (turnFirst (s - t) F)) := by
  funext i j
  simp only [turnFirst, firstB, firstC]
  module

theorem braid_second (s t : ℂ) (F : Triple → Triple → E) : turnSecond (s - t) (secondC t (secondB s F)) = secondB s (secondC t (turnSecond (s - t) F)) := by
  funext i ⟨f, b, d⟩
  cases f <;> cases b <;> cases d <;> simp [turnSecond, secondB, secondC] <;> module

theorem BC (s t : ℂ) (F : Triple → Triple → E) : firstB s (secondC t F) = secondC t (firstB s F) := by
  funext i j
  simp only [firstB, secondC, Fintype.sum_bool]
  split_ifs <;> module

theorem CB (s t : ℂ) (F : Triple → Triple → E) : firstC s (secondB t F) = secondB t (firstC s F) := by
  funext i j
  simp only [firstC, secondB, Fintype.sum_bool]
  split_ifs <;> module

theorem CC (s t : ℂ) (F : Triple → Triple → E) : firstC s (secondC t F) = secondC t (firstC s F) := by
  funext i j
  simp only [firstC, secondC, Fintype.sum_bool]
  split_ifs <;> module

theorem turn_B (k t : ℂ) (F : Triple → Triple → E) : turnFirst k (secondB t F) = secondB t (turnFirst k F) := by
  funext i j
  simp only [turnFirst, secondB, Fintype.sum_bool]
  split_ifs <;> module

theorem turn_C (k t : ℂ) (F : Triple → Triple → E) : turnFirst k (secondC t F) = secondC t (turnFirst k F) := by
  funext i j
  simp only [turnFirst, secondC, Fintype.sum_bool]
  split_ifs <;> module

theorem B_turn (k t : ℂ) (F : Triple → Triple → E) : turnSecond k (firstB t F) = firstB t (turnSecond k F) := by
  funext i j
  simp only [turnSecond, firstB]
  module

theorem C_turn (k t : ℂ) (F : Triple → Triple → E) : turnSecond k (firstC t F) = firstC t (turnSecond k F) := by
  funext i j
  simp only [turnSecond, firstC]
  module

/-- Two waves are taken away past a letter, in both orders. -/
theorem weave (s t : ℂ) {U V : Triple → Triple → E} (h : turnSecond (s - t) U = turnFirst (s - t) V) :
    turnSecond (s - t) (firstC t (secondC t (firstB s (secondB s U)))) = turnFirst (s - t) (firstB s (secondB s (firstC t (secondC t V)))) := by
  rw [← BC, C_turn, B_turn, braid_second, h, ← CB, braid_first, turn_B, turn_C]

theorem scale_C (k s : ℂ) (F : Triple → Triple → E) : firstC s (secondC s fun i j => k • F i j) = fun i j => k • firstC s (secondC s F) i j := by
  funext i j
  simp only [firstC, secondC, Fintype.sum_bool]
  split_ifs <;> module

end triples

/-- One wave past a letter, in the notation with triples. -/
theorem past_B (y : ℂ) (z : Right) (W : Bool → Bool → Acts) (i j : Triple) : wipe i.1 j.1 y (put ((z, i.2.2), j.2.2) (W i.2.1 j.2.1)) =
    ((y + z.1) ^ 2 - 1)⁻¹ • firstB (y + z.1) (secondB (y + z.1) fun i j => put ((z, i.2.2), j.2.2) (wipe i.1 j.1 y (W i.2.1 j.2.1))) i j := wipe_two y z W i j

theorem past_C (y : ℂ) (z : Right) (W : Bool → Bool → Acts) (i j : Triple) : wipe i.2.1 j.2.1 y (put ((z, i.2.2), j.2.2) (W i.1 j.1)) =
    ((y + z.1) ^ 2 - 1)⁻¹ • firstC (y + z.1) (secondC (y + z.1) fun i j => put ((z, i.2.2), j.2.2) (wipe i.2.1 j.2.1 y (W i.1 j.1))) i j := by
  rw [wipe_put]
  simp only [firstC, secondC, Fintype.sum_bool]
  split_ifs <;> module

/-- To take a wave away is linear, also for families. -/
theorem wipe_C (y : ℂ) (t : ℂ) (F : Triple → Triple → Acts) (i j : Triple) : wipe i.1 j.1 y (firstC t (secondC t F) i j) = firstC t (secondC t fun i j => wipe i.1 j.1 y (F i j)) i j := by
  simp only [firstC, secondC, Fintype.sum_bool]
  split_ifs <;> simp only [map_add, map_smul, map_zero]

theorem wipe_B (y : ℂ) (t : ℂ) (F : Triple → Triple → Acts) (i j : Triple) : wipe i.2.1 j.2.1 y (firstB t (secondB t F) i j) = firstB t (secondB t fun i j => wipe i.2.1 j.2.1 y (F i j)) i j := by
  simp only [firstB, secondB, Fintype.sum_bool]
  split_ifs <;> simp only [map_add, map_smul, map_zero]

/-- **The order of two waves that are taken away**, for all points and without any remainder. -/
theorem exact_order (y t : ℂ) (x : Acts) : ∀ a b c d : Bool, (y - t) • wipe a b y (wipe c d t x) + wipe a d y (wipe c b t x) = (y - t) • wipe c d t (wipe a b y x) + wipe a d t (wipe c b y x) := by
  induction x using every with
  | zero => intro a b c d; simp
  | add x x' h h' =>
    intro a b c d
    have := congrArg₂ (· + ·) (h a b c d) (h' a b c d)
    simp only [map_add] at this ⊢
    linear_combination (norm := module) this
  | mul k x h =>
    intro a b c d
    have := congrArg (k • ·) (h a b c d)
    simp only [map_smul] at this ⊢
    linear_combination (norm := module) this
  | one w =>
    induction w with
    | nil =>
      intro a b c d
      show (y - t) • wipe a b y (wipe c d t bare) + wipe a d y (wipe c b t bare) = (y - t) • wipe c d t (wipe a b y bare) + wipe a d t (wipe c b y bare)
      cases a <;> cases b <;> cases c <;> cases d <;> simp
    | cons l w ih =>
      intro a b c d
      obtain ⟨⟨z, e⟩, f⟩ := l
      let U : Triple → Triple → Acts := fun i j => put ((z, i.2.2), j.2.2) (wipe i.1 j.1 y (wipe i.2.1 j.2.1 t (word w)))
      let V : Triple → Triple → Acts := fun i j => put ((z, i.2.2), j.2.2) (wipe i.2.1 j.2.1 t (wipe i.1 j.1 y (word w)))
      have h : turnSecond (y - t) U = turnFirst (y - t) V := funext fun i => funext fun j => by
        have := congrArg (put ((z, i.2.2), j.2.2)) (ih i.1 j.1 i.2.1 j.2.1)
        simpa only [map_add, map_smul] using this
      have e1 : y - t = y + z.1 - (t + z.1) := by ring
      rw [e1] at h
      have W := weave (y + z.1) (t + z.1) h
      rw [← e1] at W
      have L : ∀ i j : Triple, wipe i.1 j.1 y (wipe i.2.1 j.2.1 t (put ((z, i.2.2), j.2.2) (word w))) = (((t + z.1) ^ 2 - 1)⁻¹ * ((y + z.1) ^ 2 - 1)⁻¹) • firstC (t + z.1) (secondC (t + z.1) (firstB (y + z.1) (secondB (y + z.1) U))) i j := fun i j => by
        rw [past_C t z (fun _ _ => word w) i j, map_smul, wipe_C, mul_smul]
        congr 1
        have : (fun i j : Triple => wipe i.1 j.1 y (put ((z, i.2.2), j.2.2) (wipe i.2.1 j.2.1 t (word w)))) = fun i j => ((y + z.1) ^ 2 - 1)⁻¹ • firstB (y + z.1) (secondB (y + z.1) U) i j :=
          funext fun i => funext fun j => past_B y z (fun p q => wipe p q t (word w)) i j
        rw [this, scale_C]
      have R : ∀ i j : Triple, wipe i.2.1 j.2.1 t (wipe i.1 j.1 y (put ((z, i.2.2), j.2.2) (word w))) = (((t + z.1) ^ 2 - 1)⁻¹ * ((y + z.1) ^ 2 - 1)⁻¹) • firstB (y + z.1) (secondB (y + z.1) (firstC (t + z.1) (secondC (t + z.1) V))) i j := fun i j => by
        rw [past_B y z (fun _ _ => word w) i j, map_smul, wipe_B, mul_comm, mul_smul]
        congr 1
        have : (fun i j : Triple => wipe i.2.1 j.2.1 t (put ((z, i.2.2), j.2.2) (wipe i.1 j.1 y (word w)))) = fun i j => ((t + z.1) ^ 2 - 1)⁻¹ • firstC (t + z.1) (secondC (t + z.1) V) i j :=
          funext fun i => funext fun j => past_C t z (fun p q => wipe p q y (word w)) i j
        rw [this, scale_B]
      have w0 := congrFun (congrFun W (a, c, e)) (b, d, f)
      simp only [turnSecond, turnFirst] at w0
      rw [← put_word, L (a, c, e) (b, d, f), L (a, c, e) (d, b, f), R (a, c, e) (b, d, f), R (c, a, e) (b, d, f)]
      linear_combination (norm := module) (((t + z.1) ^ 2 - 1)⁻¹ * ((y + z.1) ^ 2 - 1)⁻¹) • w0

/-- The same, solved for one order. -/
theorem exact_swap {y t s : ℂ} (e : s = y - t) (n : s ^ 2 - 1 ≠ 0) (a b c d : Bool) (x : Acts) :
    wipe a b y (wipe c d t x) = (s ^ 2 - 1)⁻¹ • (s • (s • wipe c d t (wipe a b y x) + wipe a d t (wipe c b y x)) - (s • wipe c b t (wipe a d y x) + wipe a b t (wipe c d y x))) := by
  have h := exact_order y t x a b c d
  have h' := exact_order y t x a d c b
  rw [← e] at h h'
  refine (eq_inv_smul_iff₀ n).mpr ?_
  rw [← h, ← h']
  module

/-- What is left in empty space does not change if the two directions change places. -/
theorem close_symm (y : ℂ) (x : Acts) : ∀ a b : Bool, close (wipe a b y x) = close (wipe b a y x) := by
  induction x using every with
  | zero => intro a b; simp
  | add x x' h h' => intro a b; simp only [map_add, h a b, h' a b]
  | mul k x h => intro a b; simp only [map_smul, h a b]
  | one w =>
    induction w with
    | nil =>
      intro a b
      show close (wipe a b y bare) = close (wipe b a y bare)
      cases a <;> cases b <;> simp
    | cons l w ih =>
      obtain ⟨⟨z, c⟩, d⟩ := l
      have h := ih true false
      intro a b
      rw [← put_word, wipe_put, wipe_put]
      cases a <;> cases b <;> cases c <;> cases d <;> simp [close_put, h] <;> ring

/-- **The metric at an instant**, with its first wave put back at `Y`. -/
noncomputable def strike (Y : Right) (a b : Bool) : Acts →ₗ[ℂ] Acts := ∑ e, put ((Y, b), e) ∘ₗ wipe a e (-Y.1)

theorem strike_apply (Y : Right) (a b : Bool) (x : Acts) : strike Y a b x = put ((Y, b), true) (wipe a true (-Y.1) x) + put ((Y, b), false) (wipe a false (-Y.1) x) := by
  simp only [strike, Fintype.sum_bool, LinearMap.add_apply, LinearMap.comp_apply]

/-- The part that changes sign if the two directions change places. -/
noncomputable def odd (Y : Right) : Acts →ₗ[ℂ] Acts := strike Y false true - strike Y true false

theorem odd_apply (Y : Right) (x : Acts) : odd Y x = strike Y false true x - strike Y true false x := rfl

theorem close_odd (Y : Right) (x : Acts) : close (odd Y x) = 0 := by
  simp only [odd_apply, strike_apply, map_sub, map_add, close_put, close_symm (-Y.1) x false true]
  simp

/-- **A wave passes the metric at a sharp instant.** What remains is odd in two directions. -/
theorem wipe_strike (Y : Right) (a b c d : Bool) {z s : ℂ} (hs : s = z + Y.1) (n : s ^ 2 - 1 ≠ 0) (x : Acts) :
    wipe c d z (strike Y a b x) = (s / (s ^ 2 - 1)) • ((s - 1) • strike Y a b (wipe c d z x) + strike Y c b (wipe a d z x) + strike Y a c (wipe b d z x)) + (s ^ 2 - 1)⁻¹ • (strike Y b c (wipe a d z x) - strike Y c b (wipe a d z x)) := by
  have e : s = z - -Y.1 := by rw [hs]; ring
  obtain ⟨P, hP⟩ : ∃ P : Bool → Bool → Bool → Bool → Acts, ∀ a f c d, wipe a f (-Y.1) (wipe c d z x) = P a f c d := ⟨_, fun _ _ _ _ => rfl⟩
  have sw : ∀ c d a f, wipe c d z (wipe a f (-Y.1) x) = (s ^ 2 - 1)⁻¹ • (s • (s • P a f c d + P c f a d) - (s • P a d c f + P c d a f)) := fun c d a f => by rw [exact_swap e n, hP, hP, hP, hP]
  obtain ⟨D, hD⟩ : ∃ D : Bool → Bool → Acts →ₗ[ℂ] Acts, ∀ b f, put ((Y, b), f) = D b f := ⟨_, fun _ _ => rfl⟩
  have one : ∀ f, wipe c d z (put ((Y, b), f) (wipe a f (-Y.1) x)) = (s ^ 2 - 1)⁻¹ • ((s * (s - 1)) • D b f ((s ^ 2 - 1)⁻¹ • (s • (s • P a f c d + P c f a d) - (s • P a d c f + P c d a f)))
      + s • D c f ((s ^ 2 - 1)⁻¹ • (s • (s • P a f b d + P b f a d) - (s • P a d b f + P b d a f)))
      + if d = f then ∑ m, ((s - 1) • D b m ((s ^ 2 - 1)⁻¹ • (s • (s • P a f c m + P c f a m) - (s • P a m c f + P c m a f))) + D c m ((s ^ 2 - 1)⁻¹ • (s • (s • P a f b m + P b f a m) - (s • P a m b f + P b m a f)))) else 0) := fun f => by
    rw [wipe_put, ← hs]
    simp only [sw, hD]
  rw [strike_apply Y a b x, map_add, one, one]
  simp only [strike_apply, hP, hD]
  cases d <;> simp only [Fintype.sum_bool, if_true, if_false, reduceCtorEq, map_smul, map_sub, map_add] <;> match_scalars <;> field_simp <;> ring

/-- **The odd part lets every wave pass.** -/
theorem wipe_odd (Y : Right) (c d : Bool) {z : ℂ} (n : (z + Y.1) ^ 2 - 1 ≠ 0) (x : Acts) : wipe c d z (odd Y x) = odd Y (wipe c d z x) := by
  rw [odd_apply, map_sub, wipe_strike Y false true c d rfl n, wipe_strike Y true false c d rfl n, odd_apply]
  set s := z + Y.1
  cases c <;> match_scalars <;> field_simp <;> ring

/-- Waves are taken away one after the other, and one looks at what is left in empty space. -/
noncomputable def runout : List (ℂ × Bool × Bool) → (Acts →ₗ[ℂ] ℂ)
  | [] => close
  | p :: l => runout l ∘ₗ wipe p.2.1 p.2.2 p.1

/-- The combinations that no question with points in `G` can see. -/
def mute (G : Set ℂ) : Submodule ℂ Acts where
  carrier := {x | ∀ l : List (ℂ × Bool × Bool), (∀ p ∈ l, p.1 ∈ G) → runout l x = 0}
  add_mem' h h' l hl := by rw [map_add, h l hl, h' l hl, add_zero]
  zero_mem' l _ := map_zero _
  smul_mem' k x h l hl := by rw [map_smul, h l hl, smul_zero]

variable {G : Set ℂ}

theorem mute_of (N : Submodule ℂ Acts) (h : ∀ x ∈ N, close x = 0) (k : ∀ x ∈ N, ∀ (a b : Bool), ∀ y ∈ G, wipe a b y x ∈ N) {x : Acts} (hx : x ∈ N) : x ∈ mute G := fun l => by
  induction l generalizing x with
  | nil => exact fun _ => h x hx
  | cons p l ih => exact fun hl => ih (k x hx p.2.1 p.2.2 p.1 (hl p List.mem_cons_self)) fun q hq => hl q (List.mem_cons_of_mem _ hq)

theorem close_mute {x : Acts} (h : x ∈ mute G) : close x = 0 := h [] (by simp)

theorem wipe_mute {x : Acts} (h : x ∈ mute G) (a b : Bool) {y : ℂ} (hy : y ∈ G) : wipe a b y x ∈ mute G := fun l hl =>
  h ((y, a, b) :: l) fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ hy) (hl p)

theorem put_mute {x : Acts} (h : x ∈ mute G) (z : Right) (c d : Bool) : put ((z, c), d) x ∈ mute G := by
  refine mute_of (Submodule.span ℂ {u | ∃ c d, ∃ x ∈ mute G, u = put ((z, c), d) x}) (fun u hu => ?_) (fun u hu a b y hy => ?_) (Submodule.subset_span ⟨c, d, x, h, rfl⟩)
  · induction hu using Submodule.span_induction with
    | mem u h =>
      obtain ⟨c, d, x, hx, rfl⟩ := h
      rw [close_put, close_mute hx, ite_self]
    | zero => exact map_zero _
    | add u u' _ _ h h' => rw [map_add, h, h', add_zero]
    | smul k u _ h => rw [map_smul, h, smul_zero]
  · induction hu using Submodule.span_induction with
    | mem u h =>
      obtain ⟨c, d, x, hx, rfl⟩ := h
      have P : ∀ c d a b, put ((z, c), d) (wipe a b y x) ∈ Submodule.span ℂ {u | ∃ c d, ∃ x ∈ mute G, u = put ((z, c), d) x} := fun c d a b => Submodule.subset_span ⟨c, d, _, wipe_mute hx a b hy, rfl⟩
      rw [wipe_put]
      refine Submodule.smul_mem _ _ (add_mem (add_mem (Submodule.smul_mem _ _ (P c d a b)) (Submodule.smul_mem _ _ (P a d c b))) ?_)
      split_ifs
      · exact Submodule.sum_mem _ fun m _ => add_mem (Submodule.smul_mem _ _ (P c m a m)) (P a m c m)
      · exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add u u' _ _ h h' => rw [map_add]; exact add_mem h h'
    | smul k u _ h => rw [map_smul]; exact Submodule.smul_mem _ _ h

theorem strike_mute {x : Acts} (h : x ∈ mute G) {Y : Right} (hY : -Y.1 ∈ G) (a b : Bool) : strike Y a b x ∈ mute G := by
  rw [strike_apply]
  exact add_mem (put_mute (wipe_mute h _ _ hY) _ _ _) (put_mute (wipe_mute h _ _ hY) _ _ _)

theorem odd_mute {Y : Right} (hG : ∀ z ∈ G, (z + Y.1) ^ 2 - 1 ≠ 0) (x : Acts) : odd Y x ∈ mute G :=
  mute_of (LinearMap.range (odd Y)) (fun _ ⟨x, e⟩ => e ▸ close_odd Y x) (fun _ ⟨x, e⟩ c d z hz => ⟨wipe c d z x, by rw [← e, wipe_odd Y c d (hG z hz)]⟩) ⟨x, rfl⟩

/-- **The two directions of the metric can be exchanged.** -/
theorem strike_symm {Y : Right} (hG : ∀ z ∈ G, (z + Y.1) ^ 2 - 1 ≠ 0) (a b : Bool) (x : Acts) : strike Y a b x - strike Y b a x ∈ mute G := by
  have h := odd_mute hG x
  rw [odd_apply] at h
  cases a <;> cases b
  · rw [sub_self]; exact zero_mem _
  · exact h
  · have := Submodule.neg_mem _ h
    rwa [neg_sub] at this
  · rw [sub_self]; exact zero_mem _

/-- What no question can see has no overlap with any state. -/
theorem mute_meet (hG : ∀ z : Right, z.1 ∈ G) (t : Acts) : ∀ {x : Acts}, x ∈ mute G → meet x t = 0 := by
  induction t using every with
  | zero => intro x _; exact map_zero _
  | add t t' h h' => intro x hx; rw [map_add, h hx, h' hx, add_zero]
  | mul k t h => intro x hx; rw [map_smul, h hx, smul_zero]
  | one w =>
    induction w with
    | nil =>
      intro x hx
      show meet x bare = 0
      rw [meet_comm, meet_bare]
      exact close_mute hx
    | cons l w ih =>
      intro x hx
      obtain ⟨⟨z, c⟩, d⟩ := l
      rw [← put_word, meet_comm, meet_put, meet_comm]
      exact ih (wipe_mute hx c d (hG z))

/-- **The rule for the metric at a sharp instant**, for every question that does not see the odd part. -/
theorem strike_law {Y : Right} (hG : ∀ z ∈ G, (z + Y.1) ^ 2 - 1 ≠ 0) (a b c d : Bool) {z s : ℂ} (hz : z ∈ G) (hs : s = z + Y.1) (x : Acts) (f : Acts →ₗ[ℂ] ℂ) (hf : ∀ u ∈ mute G, f u = 0) :
    f (wipe c d z (strike Y a b x)) = s / (s ^ 2 - 1) * ((s - 1) * f (strike Y a b (wipe c d z x)) + f (strike Y c b (wipe a d z x)) + f (strike Y a c (wipe b d z x))) := by
  have e := hf _ (strike_symm hG b c (wipe a d z x))
  rw [wipe_strike Y a b c d hs (by rw [hs]; exact hG z hz), map_add, map_smul, map_smul, e, smul_zero, add_zero, map_add, map_add, map_smul]
  simp only [smul_eq_mul]

#print axioms braid_first
#print axioms braid_second
#print axioms BC
#print axioms CB
#print axioms CC
#print axioms turn_B
#print axioms turn_C
#print axioms B_turn
#print axioms C_turn
#print axioms weave
#print axioms scale_C
#print axioms past_B
#print axioms past_C
#print axioms wipe_C
#print axioms wipe_B
#print axioms exact_order
#print axioms exact_swap
#print axioms close_symm
#print axioms strike_apply
#print axioms odd_apply
#print axioms close_odd
#print axioms wipe_strike
#print axioms wipe_odd
#print axioms mute_of
#print axioms close_mute
#print axioms wipe_mute
#print axioms put_mute
#print axioms strike_mute
#print axioms odd_mute
#print axioms strike_symm
#print axioms mute_meet
#print axioms strike_law
end Strike
