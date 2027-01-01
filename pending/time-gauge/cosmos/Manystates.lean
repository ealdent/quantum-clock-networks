import Manysizes
import Threesizes

/- **States without time with many places exist, for every start.**

**What is proved.** Let the energies at different places not disturb each other, which means that they commute. Then there is a solution of all equations without time for any values of the state and of all its slopes at the first sizes (`there_are_many`). So the theorem of `Manysizes` is not empty: there are `2 ^ N` free starts in the space of the content. And the equations with many times have a solution for every start (`many_times`).

On the way: the equation with one size has only one solution for each start (`only_zero`).

**How.** At each place there are operators that carry the state from the first size to any other one (`carriers`). What has nothing to do with the energy of a place passes through its operators (`passes`). So the product of the operators of all places solves the equations of all places. -/
namespace Manystates
open scoped InnerProductSpace
open Set OneTime ContinuousLinearMap Anyinside Askedsizes Branches Branchtime Onesize Sizeweight Everysize Twohistories Everyuniverse Everyage Anycontent Manysizes Topology Function

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]

/-- Left multiplication by an operator, as an operator on operators. -/
noncomputable def before (B : W →L[ℂ] W) : (W →L[ℂ] W) →L[ℝ] W →L[ℂ] W := (compL ℂ W W W B).restrictScalars ℝ

/-- The operators that turn the state and its slope at the first size into the state and its slope at every size. -/
theorem carriers {K α β : ℝ} (ab : α ≤ β) {p : ℝ → ℝ} {h : ℝ → W →L[ℂ] W} (cp : ContinuousOn p (Icc α β)) (ch : ContinuousOn h (Icc α β)) (x y : W →L[ℂ] W) :
    ∃ Θ : Bool → ℝ → W →L[ℂ] W, Θ false α = x ∧ Θ true α = y ∧ (∀ t ∈ Icc α β, HasDerivAt (Θ false) (Θ true t) t) ∧ ∀ t ∈ Icc α β, HasDerivAt (Θ true) (-((K ^ 2 * p t ^ 2 : ℝ) • (1 : W →L[ℂ] W) + (2 * K : ℝ) • h t) * Θ false t) t := by
  have c1 : Continuous (IccExtend ab ((Icc α β).restrict p)) := (continuousOn_iff_continuous_restrict.mp cp).Icc_extend'
  have c2 : Continuous (IccExtend ab ((Icc α β).restrict h)) := (continuousOn_iff_continuous_restrict.mp ch).Icc_extend'
  let E : ℝ → W →L[ℂ] W := fun t => -((K ^ 2 * IccExtend ab ((Icc α β).restrict p) t ^ 2 : ℝ) • (1 : W →L[ℂ] W) + (2 * K : ℝ) • IccExtend ab ((Icc α β).restrict h) t)
  have cE : Continuous E := (((continuous_const.mul (c1.pow 2)).smul continuous_const).add (c2.const_smul _)).neg
  let V := W →L[ℂ] W
  let A : ℝ → V × V →L[ℝ] V × V := fun t => (snd ℝ V V).prod ((before (E t)).comp (fst ℝ V V))
  obtain ⟨f, f0, hf⟩ := Solve.exists_at (A := A) (fun z => continuous_snd.comp continuous_const |>.prodMk (by
    show Continuous fun t => (E t).comp z.1
    exact cE.clm_comp continuous_const)) α (x, y)
  refine ⟨fun s t => if s then (f t).2 else (f t).1, by simp [f0], by simp [f0], fun t _ => ?_, fun t ht => ?_⟩
  · exact Smoothstory.through (fst ℝ V V) (hf t)
  · refine (Smoothstory.through (snd ℝ V V) (hf t)).congr_deriv ?_
    show E t * (f t).1 = _
    simp only [E, IccExtend_of_mem ab _ ht]
    rfl

/-- The operators of Schrödinger's equation. -/
theorem mover {α β : ℝ} (ab : α ≤ β) {k : ℝ → W →L[ℂ] W} (ck : ContinuousOn k (Icc α β)) (z : ℂ) :
    ∃ U : ℝ → W →L[ℂ] W, U α = 1 ∧ ∀ t ∈ Icc α β, HasDerivAt U ((z • k t) * U t) t := by
  have c2 : Continuous (IccExtend ab ((Icc α β).restrict k)) := (continuousOn_iff_continuous_restrict.mp ck).Icc_extend'
  obtain ⟨f, f0, hf⟩ := Solve.exists_at (A := fun t => before (z • IccExtend ab ((Icc α β).restrict k) t)) (fun y => by
    show Continuous fun t => (z • IccExtend ab ((Icc α β).restrict k) t).comp y
    exact (c2.const_smul z).clm_comp continuous_const) α (1 : W →L[ℂ] W)
  refine ⟨f, f0, fun t ht => (hf t).congr_deriv ?_⟩
  show (z • IccExtend ab ((Icc α β).restrict k) t) * f t = _
  rw [IccExtend_of_mem ab _ ht]
  rfl

/-- A start can be given at any size. -/
theorem start_anywhere {K α β b : ℝ} (ab : α ≤ β) {p : ℝ → ℝ} {h : ℝ → W →L[ℂ] W} (cp : ContinuousOn p (Icc α β)) (ch : ContinuousOn h (Icc α β)) (x y : W) : ∃ Ψ G : ℝ → W, Ψ b = x ∧ G b = y ∧ Timeless K p h α β Ψ G := by
  have c1 : Continuous (IccExtend ab ((Icc α β).restrict p)) := (continuousOn_iff_continuous_restrict.mp cp).Icc_extend'
  have c2 : Continuous (IccExtend ab ((Icc α β).restrict h)) := (continuousOn_iff_continuous_restrict.mp ch).Icc_extend'
  obtain ⟨Ψ, G, Ψ0, G0, o⟩ : ∃ Ψ G : ℝ → W, Ψ b = x ∧ G b = y ∧ ∀ t, HasDerivAt Ψ (G t) t ∧ HasDerivAt G (-((K ^ 2 * IccExtend ab ((Icc α β).restrict p) t ^ 2 : ℝ) • Ψ t + (2 * K : ℝ) • IccExtend ab ((Icc α β).restrict h) t (Ψ t))) t := by
    let A : ℝ → W × W →L[ℝ] W × W := fun t => (snd ℝ W W).prod (-((K ^ 2 * IccExtend ab ((Icc α β).restrict p) t ^ 2) • fst ℝ W W + (2 * K) • ((IccExtend ab ((Icc α β).restrict h) t).restrictScalars ℝ).comp (fst ℝ W W)))
    obtain ⟨f, f0, hf⟩ := Solve.exists_at (A := A) (fun z => by
      have a : Continuous fun t : ℝ => IccExtend ab ((Icc α β).restrict h) t z.1 := c2.clm_apply continuous_const
      exact continuous_const.prodMk (((continuous_const.mul (c1.pow 2)).smul continuous_const).add (a.const_smul _)).neg) b (x, y)
    exact ⟨fun a => (f a).1, fun a => (f a).2, by simp [f0], by simp [f0], fun t => ⟨Smoothstory.through (fst ℝ W W) (hf t), Smoothstory.through (snd ℝ W W) (hf t)⟩⟩
  refine ⟨Ψ, G, Ψ0, G0, fun t _ => (o t).1, fun t ht => (o t).2.congr_deriv ?_⟩
  rw [IccExtend_of_mem ab _ ht, IccExtend_of_mem ab _ ht]
  rfl

omit [CompleteSpace W] in
/-- What does not change is the same everywhere. -/
theorem stays_same {α β : ℝ} {f : ℝ → ℂ} (d : ∀ t ∈ Icc α β, HasDerivAt f 0 t) {b : ℝ} (hb : b ∈ Icc α β) : f b = f α :=
  constant_of_has_deriv_right_zero (fun t ht => (d t ht).continuousAt.continuousWithinAt) (fun t ht => (d t (Ico_subset_Icc_self ht)).hasDerivWithinAt) b hb

/-- For two solutions the product of one with the slope of the other, minus the reverse, never changes. -/
theorem crossed {K α β : ℝ} {p : ℝ → ℝ} {h : ℝ → W →L[ℂ] W} (self : ∀ a ∈ Icc α β, adjoint (h a) = h a) {Ψ G u g : ℝ → W} (o : Timeless K p h α β Ψ G) (o' : Timeless K p h α β u g) {b : ℝ} (hb : b ∈ Icc α β) :
    ⟪u b, G b⟫_ℂ - ⟪g b, Ψ b⟫_ℂ = ⟪u α, G α⟫_ℂ - ⟪g α, Ψ α⟫_ℂ := by
  refine stays_same (f := fun t => ⟪u t, G t⟫_ℂ - ⟪g t, Ψ t⟫_ℂ) (fun t ht => ?_) hb
  refine (((o'.slope t ht).inner ℂ (o.law t ht)).sub ((o'.law t ht).inner ℂ (o.slope t ht))).congr_deriv ?_
  have s : ⟪h t (u t), Ψ t⟫_ℂ = ⟪u t, h t (Ψ t)⟫_ℂ := by rw [← adjoint_inner_right, self t ht]
  simp only [inner_neg_left, inner_neg_right, inner_add_left, inner_add_right, ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, s]
  ring

/-- **The equation with one size has only one solution for each start.** -/
theorem only_zero {K α β : ℝ} {p : ℝ → ℝ} {h : ℝ → W →L[ℂ] W} (cp : ContinuousOn p (Icc α β)) (ch : ContinuousOn h (Icc α β)) (self : ∀ a ∈ Icc α β, adjoint (h a) = h a) {Ψ G : ℝ → W} (o : Timeless K p h α β Ψ G) (z1 : Ψ α = 0) (z2 : G α = 0) {b : ℝ} (hb : b ∈ Icc α β) : Ψ b = 0 ∧ G b = 0 := by
  have ab := hb.1.trans hb.2
  obtain ⟨u, g, u0, g0, o1⟩ := start_anywhere (K := K) (b := b) ab cp ch 0 (Ψ b)
  obtain ⟨v, k, v0, k0, o2⟩ := start_anywhere (K := K) (b := b) ab cp ch (G b) 0
  have c1 := crossed self o o1 hb
  have c2 := crossed self o o2 hb
  rw [u0, g0, z1, z2, inner_zero_left, inner_zero_right, inner_zero_right, zero_sub, sub_zero, neg_eq_zero, inner_self_eq_zero] at c1
  rw [v0, k0, z1, z2, inner_zero_left, inner_zero_right, inner_zero_right, sub_zero, sub_zero, inner_self_eq_zero] at c2
  exact ⟨c1, c2⟩

/-- What has nothing to do with the energy at a place passes through the operators of this place. -/
theorem passes {K α β : ℝ} {p : ℝ → ℝ} {h : ℝ → W →L[ℂ] W} (cp : ContinuousOn p (Icc α β)) (ch : ContinuousOn h (Icc α β)) (self : ∀ a ∈ Icc α β, adjoint (h a) = h a) {Θ : Bool → ℝ → W →L[ℂ] W} {B : W →L[ℂ] W}
    (start : ∀ s, B * Θ s α = Θ s α * B) (d1 : ∀ t ∈ Icc α β, HasDerivAt (Θ false) (Θ true t) t) (d2 : ∀ t ∈ Icc α β, HasDerivAt (Θ true) (-((K ^ 2 * p t ^ 2 : ℝ) • (1 : W →L[ℂ] W) + (2 * K : ℝ) • h t) * Θ false t) t)
    (com : ∀ t ∈ Icc α β, B * h t = h t * B) (s : Bool) {b : ℝ} (hb : b ∈ Icc α β) : B * Θ s b = Θ s b * B := by
  have app : ∀ (F : ℝ → W →L[ℂ] W) (F' : W →L[ℂ] W) (t : ℝ) (x : W), HasDerivAt F F' t → HasDerivAt (fun t => F t x) (F' x) t := fun F F' t x d => Smoothstory.through ((ContinuousLinearMap.apply ℂ W x).restrictScalars ℝ) d
  have sm : ∀ (c : ℝ) (x : W), B (c • x) = c • B x := fun c x => by rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul]
  have all : ∀ x : W, B (Θ false b x) - Θ false b (B x) = 0 ∧ B (Θ true b x) - Θ true b (B x) = 0 := fun x => by
    refine only_zero (K := K) (Ψ := fun t => B (Θ false t x) - Θ false t (B x)) (G := fun t => B (Θ true t x) - Θ true t (B x)) cp ch self ⟨fun t ht => ?_, fun t ht => ?_⟩ ?_ ?_ hb
    · exact (Smoothstory.through (B.restrictScalars ℝ) (app _ _ t x (d1 t ht))).sub (app _ _ t (B x) (d1 t ht))
    · refine ((Smoothstory.through (B.restrictScalars ℝ) (app _ _ t x (d2 t ht))).sub (app _ _ t (B x) (d2 t ht))).congr_deriv ?_
      have c : B (h t (Θ false t x)) = h t (B (Θ false t x)) := congrArg (fun F : W →L[ℂ] W => F (Θ false t x)) (com t ht)
      show B ((-((K ^ 2 * p t ^ 2 : ℝ) • (1 : W →L[ℂ] W) + (2 * K : ℝ) • h t)) (Θ false t x)) - (-((K ^ 2 * p t ^ 2 : ℝ) • (1 : W →L[ℂ] W) + (2 * K : ℝ) • h t)) (Θ false t (B x)) = _
      simp only [ContinuousLinearMap.neg_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply, map_neg, map_add, sm, c, map_sub, smul_sub]
      abel
    · exact sub_eq_zero.mpr (congrArg (fun F : W →L[ℂ] W => F x) (start false))
    · exact sub_eq_zero.mpr (congrArg (fun F : W →L[ℂ] W => F x) (start true))
  ext x
  cases s
  · exact sub_eq_zero.mp (all x).1
  · exact sub_eq_zero.mp (all x).2

section product
variable {ι : Type*} [DecidableEq ι] {V : Type*} [NormedRing V] [NormedAlgebra ℝ V]

/-- The slope of a product in the size of one place. -/
theorem list_moves (F : ι → ℝ → V) {i : ι} {D : V} (a : ι → ℝ) (d : HasDerivAt (F i) D (a i)) : ∀ L : List ι, L.Nodup → i ∈ L → HasDerivAt (fun t => (L.map fun j => F j (update a i t j)).prod) ((L.map fun j => if j = i then D else F j (a j)).prod) (a i)
  | [], _, h => absurd h List.not_mem_nil
  | j :: L, nd, h => by
    have rest : i ∉ L → ∀ t, (L.map fun j => F j (update a i t j)).prod = (L.map fun j => if j = i then D else F j (a j)).prod := fun n t => by
      congr 1
      refine List.map_congr_left fun j hj => ?_
      have ne : j ≠ i := fun e => n (e ▸ hj)
      rw [update_of_ne ne, if_neg ne]
    simp only [List.map_cons, List.prod_cons]
    rcases eq_or_ne j i with rfl | ne
    · have n := (List.nodup_cons.mp nd).1
      simp only [rest n, update_self, if_true]
      exact d.mul_const _
    · have m := (List.mem_cons.mp h).resolve_left ne.symm
      simp only [update_of_ne ne, if_neg ne]
      exact (list_moves F a d L (List.nodup_cons.mp nd).2 m).const_mul _

omit [NormedAlgebra ℝ V] in
/-- A factor at one place can be taken out of the product if it passes through the other ones. -/
theorem pull_out (F : ι → V) {i : ι} {C : V} (com : ∀ j, j ≠ i → C * F j = F j * C) : ∀ L : List ι, L.Nodup → i ∈ L → (L.map fun j => if j = i then C * F i else F j).prod = C * (L.map F).prod
  | [], _, h => absurd h List.not_mem_nil
  | j :: L, nd, h => by
    simp only [List.map_cons, List.prod_cons]
    rcases eq_or_ne j i with rfl | ne
    · have n := (List.nodup_cons.mp nd).1
      rw [if_pos rfl, mul_assoc]
      congr 3
      refine List.map_congr_left fun k hk => ?_
      rw [if_neg fun e : k = j => n (e ▸ hk)]
    · have m := (List.mem_cons.mp h).resolve_left ne.symm
      rw [if_neg ne, pull_out F com L (List.nodup_cons.mp nd).2 m, ← mul_assoc, ← com j ne, mul_assoc]
end product

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ι → ℝ} {p : ι → ℝ → ℝ} {h : ι → ℝ → W →L[ℂ] W} {α β : ι → ℝ}

/-- **There is a state for every start.** The state and all its slopes can be given freely at the first sizes of all places. What is needed is that the energies of different places do not disturb each other. -/
theorem there_are_many (ab : ∀ i, α i ≤ β i) (cp : ∀ i, ContinuousOn (p i) (Icc (α i) (β i))) (ch : ∀ i, ContinuousOn (h i) (Icc (α i) (β i))) (self : ∀ i, ∀ a ∈ Icc (α i) (β i), adjoint (h i a) = h i a)
    (com : ∀ i j, i ≠ j → ∀ s ∈ Icc (α i) (β i), ∀ t ∈ Icc (α j) (β j), h i s * h j t = h j t * h i s) (x : (ι → Bool) → W) :
    ∃ X : (ι → Bool) → (ι → ℝ) → W, Places K p h α β X ∧ ∀ S, X S α = x S := by
  choose Θ Θ1 Θ2 d1 d2 using fun (i : ι) (r : Bool) => carriers (K := K i) (ab i) (cp i) (ch i) (if r = false then 1 else 0) (if r = true then 1 else 0)
  have at0 : ∀ i r s, Θ i r s (α i) = if r = s then 1 else 0 := fun i r s => by
    cases s
    · exact Θ1 i r
    · exact Θ2 i r
  have L := Finset.nodup_toList (Finset.univ : Finset ι)
  have mem : ∀ i, i ∈ (Finset.univ : Finset ι).toList := fun i => Finset.mem_toList.mpr (Finset.mem_univ i)
  have app : ∀ (F : ℝ → W →L[ℂ] W) (F' : W →L[ℂ] W) (t : ℝ) (x : W), HasDerivAt F F' t → HasDerivAt (fun t => F t x) (F' x) t := fun F F' t x d => Smoothstory.through ((ContinuousLinearMap.apply ℂ W x).restrictScalars ℝ) d
  let X : (ι → Bool) → (ι → ℝ) → W := fun S a => ∑ R : ι → Bool, ((Finset.univ : Finset ι).toList.map fun j => Θ j (R j) (S j) (a j)).prod (x R)
  have entry : ∀ (i : ι) (S R : ι → Bool) (a : ι → ℝ), (fun j => if j = i then Θ i (R i) true (a i) else Θ j (R j) (S j) (a j)) = fun j => Θ j (R j) (update S i true j) (a j) := fun i S R a => by
    funext j
    rcases eq_or_ne j i with rfl | ne
    · rw [if_pos rfl, update_self]
    · rw [if_neg ne, update_of_ne ne]
  refine ⟨X, ⟨fun i S hS a ha => ?_, fun i S hS a ha => ?_⟩, fun S => ?_⟩
  · refine sum_slopes _ fun R _ => ?_
    have := list_moves (fun j => Θ j (R j) (S j)) (D := Θ i (R i) true (a i)) a (by beta_reduce; rw [hS]; exact d1 i (R i) (a i) (ha i)) _ L (mem i)
    rw [entry i S R a] at this
    exact app _ _ _ (x R) this
  · obtain ⟨C, hC⟩ : ∃ C : W →L[ℂ] W, C = -((K i ^ 2 * p i (a i) ^ 2 : ℝ) • (1 : W →L[ℂ] W) + (2 * K i : ℝ) • h i (a i)) := ⟨_, rfl⟩
    have total : -((K i ^ 2 * p i (a i) ^ 2 : ℝ) • X S a + (2 * K i : ℝ) • h i (a i) (X S a)) = ∑ R : ι → Bool, C (((Finset.univ : Finset ι).toList.map fun j => Θ j (R j) (S j) (a j)).prod (x R)) := by
      rw [← map_sum, hC]
      rfl
    rw [total]
    refine sum_slopes _ fun R _ => ?_
    have := list_moves (fun j => Θ j (R j) (update S i true j)) (D := C * Θ i (R i) (S i) (a i)) a (by beta_reduce; rw [update_self, hS, hC]; exact d2 i (R i) (a i) (ha i)) _ L (mem i)
    have same : ((Finset.univ : Finset ι).toList.map fun j => if j = i then C * Θ i (R i) (S i) (a i) else Θ j (R j) (update S i true j) (a j)) = (Finset.univ : Finset ι).toList.map fun j => if j = i then C * Θ i (R i) (S i) (a i) else Θ j (R j) (S j) (a j) := by
      refine List.map_congr_left fun j _ => ?_
      rcases eq_or_ne j i with rfl | ne
      · rw [if_pos rfl, if_pos rfl]
      · rw [if_neg ne, if_neg ne, update_of_ne ne]
    rw [same, pull_out (fun j => Θ j (R j) (S j) (a j)) (fun j ne => ?_) _ L (mem i)] at this
    · exact app _ _ _ (x R) this
    · refine passes (cp j) (ch j) (self j) (fun s => ?_) (d1 j (R j)) (d2 j (R j)) (fun t ht => ?_) (S j) (ha j)
      · rw [at0]
        split_ifs <;> simp
      · have c := com i j ne.symm (a i) (ha i) t ht
        rw [hC, neg_mul, mul_neg, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, c]
  · show ∑ R : ι → Bool, _ = _
    rw [Finset.sum_eq_single S]
    · have : ((Finset.univ : Finset ι).toList.map fun j => Θ j (S j) (S j) (α j)).prod = 1 := List.prod_eq_one fun y hy => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
        rw [at0, if_pos rfl]
      rw [this, ContinuousLinearMap.one_apply]
    · intro R _ ne
      obtain ⟨j, hj⟩ := Function.ne_iff.mp ne
      have : ((Finset.univ : Finset ι).toList.map fun j => Θ j (R j) (S j) (α j)).prod = 0 := List.prod_eq_zero (List.mem_map.mpr ⟨j, mem j, by rw [at0, if_neg hj]⟩)
      rw [this, ContinuousLinearMap.zero_apply]
    · intro h
      exact absurd (Finset.mem_univ S) h

/-- The same for the operators of Schrödinger's equation. -/
theorem passes_one {α β : ℝ} {k : ℝ → W →L[ℂ] W} (self : ∀ a ∈ Icc α β, adjoint (k a) = k a) {U : ℝ → W →L[ℂ] W} {B : W →L[ℂ] W} (b : Bool) (U0 : U α = 1) (d : ∀ t ∈ Icc α β, HasDerivAt U (((if b then -Complex.I else Complex.I) • k t) * U t) t)
    (com : ∀ t ∈ Icc α β, B * k t = k t * B) {t : ℝ} (ht : t ∈ Icc α β) : B * U t = U t * B := by
  have app : ∀ (F : ℝ → W →L[ℂ] W) (F' : W →L[ℂ] W) (t : ℝ) (x : W), HasDerivAt F F' t → HasDerivAt (fun t => F t x) (F' x) t := fun F F' t x d => Smoothstory.through ((ContinuousLinearMap.apply ℂ W x).restrictScalars ℝ) d
  ext x
  have law : ∀ s ∈ Icc α β, HasDerivAt (fun s => B (U s x) - U s (B x)) ((if b then -Complex.I else Complex.I) • k s (B (U s x) - U s (B x))) s := fun s hs => by
    refine ((Smoothstory.through (B.restrictScalars ℝ) (app _ _ s x (d s hs))).sub (app _ _ s (B x) (d s hs))).congr_deriv ?_
    have c : B (k s (U s x)) = k s (B (U s x)) := congrArg (fun F : W →L[ℂ] W => F (U s x)) (com s hs)
    show B ((if b then -Complex.I else Complex.I) • k s (U s x)) - (if b then -Complex.I else Complex.I) • k s (U s (B x)) = _
    rw [map_smul, c, map_sub, smul_sub]
  have zero : ‖B (U t x) - U t (B x)‖ = ‖B (U α x) - U α (B x)‖ := by
    cases b
    · exact same_norm (k := fun s => -k s) (fun s hs => by rw [map_neg, self s hs]) (v := fun s => B (U s x) - U s (B x)) (fun s hs => (law s hs).congr_deriv (by rw [if_neg Bool.false_ne_true, ContinuousLinearMap.neg_apply, smul_neg, neg_neg])) ht
    · exact same_norm self (v := fun s => B (U s x) - U s (B x)) (fun s hs => (law s hs).congr_deriv (by rw [if_pos rfl, neg_smul])) ht
  rw [U0, ContinuousLinearMap.one_apply, ContinuousLinearMap.one_apply, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at zero
  exact zero

/-- **The equations with many times have a solution for every start.** -/
theorem many_times (ab : ∀ i, α i ≤ β i) (pos : ∀ i, ∀ a ∈ Icc (α i) (β i), 0 < p i a) (cp : ∀ i, ContinuousOn (p i) (Icc (α i) (β i))) (ch : ∀ i, ContinuousOn (h i) (Icc (α i) (β i))) (self : ∀ i, ∀ a ∈ Icc (α i) (β i), adjoint (h i a) = h i a)
    (com : ∀ i j, i ≠ j → ∀ s ∈ Icc (α i) (β i), ∀ t ∈ Icc (α j) (β j), h i s * h j t = h j t * h i s) (x : (ι → Bool) → W) :
    ∃ φ : (ι → Bool) → (ι → ℝ) → W, Fingers p h α β φ ∧ ∀ e, φ e α = x e := by
  have ck : ∀ i, ContinuousOn (pull (p i) (h i)) (Icc (α i) (β i)) := fun i => ((cp i).inv₀ fun a ha => (pos i a ha).ne').smul (ch i)
  have sk : ∀ i, ∀ a ∈ Icc (α i) (β i), adjoint (pull (p i) (h i) a) = pull (p i) (h i) a := fun i a ha => by rw [pull, ← Complex.coe_smul, map_smulₛₗ, self i a ha, Complex.conj_ofReal]
  choose U U0 dU using fun (i : ι) (b : Bool) => mover (ab i) (ck i) (if b then -Complex.I else Complex.I)
  have L := Finset.nodup_toList (Finset.univ : Finset ι)
  have mem : ∀ i, i ∈ (Finset.univ : Finset ι).toList := fun i => Finset.mem_toList.mpr (Finset.mem_univ i)
  refine ⟨fun e a => ((Finset.univ : Finset ι).toList.map fun j => U j (e j) (a j)).prod (x e), ⟨fun i e a ha => ?_⟩, fun e => ?_⟩
  · have := list_moves (fun j => U j (e j)) a (dU i (e i) (a i) (ha i)) _ L (mem i)
    rw [pull_out (fun j => U j (e j) (a j)) (fun j ne => ?_) _ L (mem i)] at this
    · exact Smoothstory.through ((ContinuousLinearMap.apply ℂ W (x e)).restrictScalars ℝ) this
    · refine passes_one (sk j) (e j) (U0 j (e j)) (dU j (e j)) (fun t ht => ?_) (ha j)
      have c := com i j ne.symm (a i) (ha i) t ht
      simp only [pull, smul_mul_assoc, mul_smul_comm, c]
      rw [smul_comm (p j t)⁻¹, smul_comm (p j t)⁻¹ (p i (a i))⁻¹]
  · have : ((Finset.univ : Finset ι).toList.map fun j => U j (e j) (α j)).prod = 1 := List.prod_eq_one fun y hy => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
      exact U0 j (e j)
    show ((Finset.univ : Finset ι).toList.map fun j => U j (e j) (α j)).prod (x e) = _
    rw [this, ContinuousLinearMap.one_apply]

#print axioms carriers
#print axioms mover
#print axioms start_anywhere
#print axioms stays_same
#print axioms crossed
#print axioms only_zero
#print axioms passes
#print axioms list_moves
#print axioms pull_out
#print axioms there_are_many
#print axioms passes_one
#print axioms many_times
end Manystates
