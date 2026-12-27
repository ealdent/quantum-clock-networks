import Std

/-!
Finite reconstruction and ambiguity for unordered pure-state snapshots.

Only the support of a pair statistic is needed for reconstruction. In the
application the statistic is squared overlap. The algebra generating this
support, and the passage from Gram equality to isometry, are separate.
Indices below range over naturals with explicit bounds.
-/

namespace Chronology

/-- A reindexing of 0,...,n-1. Values outside the block do not matter. -/
structure Shuffle (n : Nat) (p : Nat → Nat) : Prop where
  bound : ∀ i, i < n → p i < n
  inj : ∀ i j, i < n → j < n → p i = p j → i = j
  onto : ∀ x, x < n → ∃ i, i < n ∧ p i = x

/-- The unordered graph at the threshold. -/
def Edge (m x y : Nat) : Prop := x + m < y ∨ y + m < x

/-- The only constraint on a competing explanation: pairs of positions
    at the same separation have the same edge status. -/
def SameLag (m : Nat) (p : Nat → Nat) : Prop :=
  ∀ i j k l, i ≤ j → j ≤ 2*m → k ≤ l → l ≤ 2*m → j-i = l-k →
    Edge m (p i) (p j) → Edge m (p k) (p l)

def Short (m : Nat) (p : Nat → Nat) : Prop :=
  ∀ i j, i ≤ j → j ≤ 2*m → j ≤ i + m → ¬ Edge m (p i) (p j)

/-- Elementary interval pigeonhole principle, including a zero upper bound. -/
theorem packing (n k : Nat) (f : Nat → Nat)
    (bound : ∀ i, i ≤ n → f i ≤ k)
    (inj : ∀ i j, i ≤ n → j ≤ n → f i = f j → i = j) : n ≤ k := by
  induction n generalizing f k with
  | zero => omega
  | succ n ih =>
    have last := bound (n+1) (by omega)
    have diff : ∀ i, i ≤ n → f i ≠ f (n+1) := by
      intro i hi h
      have := inj i (n+1) (by omega) (by omega) h
      omega
    have pos : 0 < k := by
      have := diff 0 (by omega)
      have := bound 0 (by omega)
      omega
    let g := fun i => if f i = k then f (n+1) else f i
    have small : ∀ i, i ≤ n → g i ≤ k-1 := by
      intro i hi
      have := bound i (by omega)
      have := diff i hi
      unfold g
      split <;> omega
    have one : ∀ i j, i ≤ n → j ≤ n → g i = g j → i = j := by
      intro i j hi hj he
      apply inj i j (by omega) (by omega)
      have := diff i hi
      have := diff j hj
      unfold g at he
      split at he <;> split at he <;> omega
    have := ih (k-1) g small one
    omega

/-- The isolated vertex rules out every edge of lag at most m, in ANY
    competing consecutive-step model, whatever its return amplitudes. -/
theorem forcedShort {m : Nat} {p : Nat → Nat}
    (b : Shuffle (2*m+1) p) (u : SameLag m p) : Short m p := by
  obtain ⟨c,hc,e⟩ := b.onto m (by omega)
  intro i j ij hj hlag edge
  by_cases h : c ≤ m
  · have hx := b.bound (c+(j-i)) (by omega)
    have := u i j c (c+(j-i)) ij hj (by omega) (by omega) (by omega) edge
    unfold Edge at this
    omega
  · have hx := b.bound (c-(j-i)) (by omega)
    have := u i j (c-(j-i)) c ij hj (by omega) (by omega) (by omega) edge
    unfold Edge at this
    omega

theorem shortPair {m : Nat} {p : Nat → Nat} (s : Short m p)
    (i j : Nat) (hi : i ≤ 2*m) (hj : j ≤ 2*m)
    (a : i ≤ j+m) (b : j ≤ i+m) : ¬ Edge m (p i) (p j) := by
  by_cases h : i ≤ j
  · exact s i j h hj b
  · have := s j i (by omega) hi a
    unfold Edge at *
    omega

/-- Choose the orientation by placing the preimage of zero on the left.
    The two cliques of short separations then map to the corresponding
    two intervals. The overlap of their constraints forces every rank. -/
theorem oriented {m : Nat} {p : Nat → Nat} (hm : 0 < m)
    (b : Shuffle (2*m+1) p) (s : Short m p)
    (a : Nat) (ha : a ≤ m) (ea : p a = 0) : ∀ i, i ≤ 2*m → p i = i := by
  have left : ∀ i, i ≤ m → p i ≤ m := by
    intro i hi
    have := shortPair s i a (by omega) (by omega) (by omega) (by omega)
    unfold Edge at this
    omega
  obtain ⟨z, hz, ez⟩ := b.onto (2*m) (by omega)
  have zr : m < z := by
    by_cases h : z ≤ m
    · have := left z h
      omega
    · omega
  have right : ∀ i, m ≤ i → i ≤ 2*m → m ≤ p i := by
    intro i hi hi'
    have := shortPair s i z hi' (by omega) (by omega) (by omega)
    unfold Edge at this
    omega
  have mid : p m = m := by
    have := left m (by omega)
    have := right m (by omega) (by omega)
    omega
  have lower : ∀ i, i ≤ m → i ≤ p i := by
    intro i hi
    apply packing i (p i) (fun j => p (m+j)-m)
    · intro j hj
      have := s i (m+j) (by omega) (by omega) (by omega)
      unfold Edge at this
      omega
    · intro j k hj hk h
      have := right (m+j) (by omega) (by omega)
      have := right (m+k) (by omega) (by omega)
      have e := b.inj (m+j) (m+k) (by omega) (by omega) (by omega)
      omega
  have leftEq : ∀ i, i ≤ m → p i = i := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi
      by_cases e : i = m
      · exact e ▸ mid
      obtain ⟨j,hj,ej⟩ := b.onto i (by omega)
      have jl : j ≤ m := by
        by_cases h : m ≤ j
        · have := right j h (by omega)
          omega
        · omega
      have := lower j jl
      by_cases lt : j < i
      · have := ih j lt jl
        omega
      · have : j = i := by omega
        exact this ▸ ej
  have upper : ∀ i, i ≤ 2*m → p i ≤ i := by
    intro i hi
    by_cases h : i ≤ m
    · exact Nat.le_of_eq (leftEq i h)
    · have := s (i-m) i (by omega) hi (by omega)
      have he := leftEq (i-m) (by omega)
      unfold Edge at this
      omega
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have := upper i hi
    by_cases lt : p i < i
    · have e := ih (p i) lt (by omega)
      have := b.inj (p i) i (by omega) (by omega) e
      omega
    · omega

/-- Exact uniqueness up to reversal. The proof needs no clock generator,
    spectrum, dimension or phase data for the competing explanation. -/
theorem reconstruction {m : Nat} {p : Nat → Nat} (hm : 0 < m)
    (b : Shuffle (2*m+1) p) (u : SameLag m p) :
    (∀ i, i ≤ 2*m → p i = i) ∨ (∀ i, i ≤ 2*m → p i = 2*m-i) := by
  have s := forcedShort b u
  obtain ⟨a,ha,ea⟩ := b.onto 0 (by omega)
  by_cases h : a ≤ m
  · exact Or.inl (oriented hm b s a h ea)
  right
  let q := fun i => p (2*m-i)
  have qb : Shuffle (2*m+1) q := by
    constructor
    · intro i _
      exact b.bound _ (by omega)
    · intro i j hi hj e
      have := b.inj (2*m-i) (2*m-j) (by omega) (by omega) e
      omega
    · intro x hx
      obtain ⟨i,hi,e⟩ := b.onto x hx
      refine ⟨2*m-i,by omega,?_⟩
      unfold q
      rw [show 2*m-(2*m-i) = i by omega, e]
  have qs : Short m q := by
    intro i j hij hj hlag
    exact shortPair s (2*m-i) (2*m-j) (by omega) (by omega) (by omega) (by omega)
  have qe : q (2*m-a) = 0 := by
    unfold q
    rw [show 2*m-(2*m-a) = a by omega, ea]
  intro i hi
  have e := oriented hm qb qs (2*m-a) (by omega) qe (2*m-i) (by omega)
  unfold q at e
  rwa [show 2*m-(2*m-i) = i by omega] at e

/-- A short block contains adjacent indices orthogonal to every other ray.
    No inner product, even with phase information, records their order. -/
def swapAt (a i : Nat) := if i = a then a+1 else if i = a+1 then a else i

theorem involution (a i : Nat) : swapAt a (swapAt a i) = i := by
  unfold swapAt
  repeat
    first | omega | split

theorem ambiguity {α : Type} {n m : Nat} (lo : 3 ≤ n) (hi : n ≤ 2*m)
    (G : Nat → Nat → α) (one zero : α)
    (diag : ∀ i, i < n → G i i = one)
    (short : ∀ i j, i < n → j < n → i ≠ j → ¬Edge m i j → G i j = zero) :
    ∃ p, Shuffle n p ∧ (∃ i, i < n ∧ p i ≠ i) ∧
      (∃ i, i < n ∧ p i ≠ n-1-i) ∧
      ∀ i j, i < n → j < n → G (p i) (p j) = G i j := by
  let a := n-(m+1)
  have a1 : a+1 < n := by unfold a; omega
  have a2 : a+1 ≤ m := by unfold a; omega
  have a3 : n ≤ a+m+1 := by unfold a; omega
  let p := swapAt a
  have moved : ∀ i, p i ≠ i → (i = a ∨ i = a+1) ∧ (p i = a ∨ p i = a+1) := by
    intro i
    unfold p swapAt
    split
    · omega
    · split <;> omega
  have bound : ∀ i, i < n → p i < n := by
    intro i hi'
    by_cases h : p i = i
    · omega
    · have := moved i h
      omega
  have undo : ∀ i, p (p i) = i := involution a
  have inj : ∀ i j, p i = p j → i = j := by
    intro i j h
    rw [← undo i, ← undo j, h]
  refine ⟨p, ⟨bound, fun i j _ _ => inj i j, fun x hx => ⟨p x, bound _ hx, undo _⟩⟩,
          ⟨a, by omega, ?_⟩, ⟨0,by omega,?_⟩, ?_⟩
  · simp [p,swapAt]
  · unfold p swapAt
    split
    · omega
    · split <;> omega
  intro i j hi' hj'
  have ib := bound _ hi'
  have jb := bound _ hj'
  by_cases eq : i = j
  · subst j
    rw [diag _ ib,diag _ hi']
  by_cases same : p i = i ∧ p j = j
  · rw [same.1,same.2]
  have change : (i = a ∨ i = a+1) ∧ (p i = a ∨ p i = a+1) ∨
                (j = a ∨ j = a+1) ∧ (p j = a ∨ p j = a+1) := by
    by_cases e : p i = i
    · exact Or.inr (moved j (fun f => same ⟨e,f⟩))
    · exact Or.inl (moved i e)
  rw [short _ _ ib jb (fun e => eq (inj i j e)) (by unfold Edge; omega),
      short _ _ hi' hj' eq (by unfold Edge; omega)]


/-! Retaining only two bands is enough. Unlike full support, this can
    tolerate a dimension-independent measurement error. -/

def Band (m i j : Nat) : Prop :=
  (i+m < j ∧ j ≤ i+m+2) ∨ (j+m < i ∧ i ≤ j+m+2)

def ConstantBands (m : Nat) (p : Nat → Nat) : Prop :=
  ∀ i j k l, i ≤ j → j ≤ 2*m → k ≤ l → l ≤ 2*m → j-i = l-k →
    Band m (p i) (p j) → Band m (p k) (p l)

/-- The middle position must be the unique isolated vertex. -/
theorem bandShort {m : Nat} {p : Nat → Nat}
    (b : Shuffle (2*m+1) p) (u : ConstantBands m p)
    {i j : Nat} (hi : i ≤ 2*m) (hj : j ≤ 2*m)
    (h : Band m (p i) (p j)) : i+m < j ∨ j+m < i := by
  obtain ⟨c,hc,e⟩ := b.onto m (by omega)
  have ord : ∀ a d, a ≤ d → d ≤ 2*m → Band m (p a) (p d) → a+m < d := by
    intro a d ha hd ad
    by_cases long : a+m < d
    · exact long
    by_cases left : c ≤ m
    · have hx := b.bound (c+(d-a)) (by omega)
      have := u a d c (c+(d-a)) ha hd (by omega) (by omega) (by omega) ad
      unfold Band at this
      omega
    · have hx := b.bound (c-(d-a)) (by omega)
      have := u a d (c-(d-a)) c ha hd (by omega) (by omega) (by omega) ad
      unfold Band at this
      omega
  by_cases ij : i ≤ j
  · exact Or.inl (ord i j ij hj h)
  exact Or.inr (ord j i (by omega) hi (Or.symm h))

/-- Every vertex other than the middle and the two endpoints has
    two distinct neighbors. -/
theorem twoNeighbors {m x : Nat} (hx : x ≤ 2*m)
    (a : x ≠ m-1) (b : x ≠ m) (c : x ≠ m+1) :
    ∃ y z, y ≤ 2*m ∧ z ≤ 2*m ∧ y ≠ z ∧ Band m x y ∧ Band m x z := by
  by_cases h : x < m
  · exact ⟨x+m+1,x+m+2,by unfold Band; omega⟩
  exact ⟨x-(m+1),x-(m+2),by unfold Band; omega⟩

theorem bandForcing {m : Nat} {p : Nat → Nat} (hm : 0 < m)
    (b : Shuffle (2*m+1) p) (u : ConstantBands m p) :
    p m = m ∧ (p (m-1) = m-1 ∨ p (m-1) = m+1) ∧
    (∀ i, i < m → Band m (p i) (p (i+m+1))) ∧
    (∀ i, i+1 < m → Band m (p i) (p (i+m+2))) := by
  have near : ∀ i, i ≤ 2*m → p i ≠ m →
      ∃ j, j ≤ 2*m ∧ Band m (p i) (p j) := by
    intro i hi ne
    have pi := b.bound i (by omega)
    have aux : ∃ y, y ≤ 2*m ∧ Band m (p i) y := by
      by_cases h : p i < m
      · exact ⟨p i+m+1,by unfold Band; omega⟩
      exact ⟨p i-(m+1),by unfold Band; omega⟩
    obtain ⟨y,hy,ey⟩ := aux
    obtain ⟨j,hj,ej⟩ := b.onto y (by omega)
    exact ⟨j,by omega,ej.symm ▸ ey⟩
  have mid : p m = m := by
    by_cases h : p m = m
    · exact h
    obtain ⟨j,hj,e⟩ := near m (by omega) h
    have := bandShort b u (by omega) hj e
    omega
  have neq : ∀ i j, i ≤ 2*m → j ≤ 2*m → i ≠ j → p i ≠ p j :=
    fun i j hi hj h he => h (b.inj i j (by omega) (by omega) he)
  have two : ∀ i, i ≤ 2*m → p i ≠ m-1 → p i ≠ m → p i ≠ m+1 →
      ∃ j k, j ≤ 2*m ∧ k ≤ 2*m ∧ j ≠ k ∧ Band m (p i) (p j) ∧
          Band m (p i) (p k) ∧ (i+m < j ∨ j+m < i) ∧ (i+m < k ∨ k+m < i) := by
    intro i hi a c d
    have pi := b.bound i (by omega)
    obtain ⟨y,z,hy,hz,yz,ey,ez⟩ := twoNeighbors (by omega : p i ≤ 2*m) a c d
    obtain ⟨j,hj,ej⟩ := b.onto y (by omega)
    obtain ⟨k,hk,ek⟩ := b.onto z (by omega)
    subst y z
    exact ⟨j,k,by omega,by omega,fun h => yz (congrArg p h),ey,ez,
      bandShort b u hi (by omega) ey,bandShort b u hi (by omega) ez⟩
  have leaves : ∀ i, i = m-1 ∨ i = m+1 → p i = m-1 ∨ p i = m+1 := by
    intro i hi
    have diff := neq i m (by omega) (by omega) (by omega)
    by_cases a : p i = m-1
    · exact Or.inl a
    by_cases c : p i = m+1
    · exact Or.inr c
    obtain ⟨j,k,hj,hk,jk,_,_,e,f⟩ := two i (by omega) a (by omega) c
    omega
  have left := leaves (m-1) (Or.inl rfl)
  refine ⟨mid,left,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,e⟩ := near (m-1) (by omega) (by omega)
    have := bandShort b u (by omega) hj e
    exact u (m-1) j i (i+m+1) (by omega) hj (by omega) (by omega) (by omega) e
  · intro i hi
    have right := leaves (m+1) (Or.inr rfl)
    have := neq (m-1) (m+1) (by omega) (by omega) (by omega)
    have := neq (m-2) (m-1) (by omega) (by omega) (by omega)
    have := neq (m-2) m (by omega) (by omega) (by omega)
    have := neq (m-2) (m+1) (by omega) (by omega) (by omega)
    obtain ⟨j,k,hj,hk,jk,e,f,g,h⟩ := two (m-2) (by omega) (by omega) (by omega) (by omega)
    by_cases a : j = 2*m
    · exact u (m-2) j i (i+m+2) (by omega) hj (by omega) (by omega) (by omega) e
    exact u (m-2) k i (i+m+2) (by omega) hk (by omega) (by omega) (by omega) f


theorem bandOriented {m : Nat} {p : Nat → Nat} (hm : 0 < m)
    (b : Shuffle (2*m+1) p) (u : ConstantBands m p)
    (o : p (m-1) = m-1) : ∀ i, i ≤ 2*m → p i = i := by
  obtain ⟨mid,_,one,two⟩ := bandForcing hm b u
  have chain : ∀ k, k < m →
      p (m-1-k) = m-1-k ∧ p (m-1-k+m+1) = m-1-k+m+1 := by
    intro k
    induction k with
    | zero =>
      intro _
      have e := one (m-1) (by omega)
      have := b.bound (m-1+m+1) (by omega)
      unfold Band at e
      simp only [Nat.sub_zero]
      omega
    | succ k ih =>
      intro hi
      let j := m-1-(k+1)
      have jt : j+1 < m := by unfold j; omega
      have h := ih (by omega)
      rw [show m-1-k = j+1 by unfold j; omega,
          show j+1+m+1 = j+m+2 by omega] at h
      have ne : p j ≠ p (j+1) :=
        fun e => absurd (b.inj j (j+1) (by omega) (by omega) e) (by omega)
      have e := two j jt
      have e1 := one j (by omega)
      have ne1 : p (j+m+1) ≠ p (j+m+2) :=
        fun e => absurd (b.inj (j+m+1) (j+m+2) (by omega) (by omega) e) (by omega)
      have bj := b.bound j (by omega)
      unfold Band at e e1
      change p j = j ∧ p (j+m+1) = j+m+1
      omega
  intro i hi
  by_cases e : i = m
  · exact e ▸ mid
  by_cases h : i < m
  · have := (chain (m-1-i) (by omega)).1
    rwa [show m-1-(m-1-i) = i by omega] at this
  have := (chain (2*m-i) (by omega)).2
  rwa [show m-1-(2*m-i)+m+1 = i by omega] at this

/-- Uniqueness from the two-band path alone, even if all weaker
    signals are missing. -/
theorem twoBandReconstruction {m : Nat} {p : Nat → Nat} (hm : 0 < m)
    (b : Shuffle (2*m+1) p) (u : ConstantBands m p) :
    (∀ i, i ≤ 2*m → p i = i) ∨ (∀ i, i ≤ 2*m → p i = 2*m-i) := by
  rcases (bandForcing hm b u).2.1 with e|e
  · exact Or.inl (bandOriented hm b u e)
  right
  let q := fun i => 2*m-p i
  have qb : Shuffle (2*m+1) q := by
    constructor
    · intro i _
      unfold q
      omega
    · intro i j hi hj h
      have := b.bound i hi
      have := b.bound j hj
      unfold q at h
      exact b.inj i j hi hj (by omega)
    · intro x hx
      obtain ⟨i,hi,ei⟩ := b.onto (2*m-x) (by omega)
      exact ⟨i,hi,by unfold q; omega⟩
  have qu : ConstantBands m q := by
    intro i j k l ij hj kl hl same ed
    have := b.bound i (by omega)
    have := b.bound j (by omega)
    have := b.bound k (by omega)
    have := b.bound l (by omega)
    unfold q Band at ed ⊢
    have z := u i j k l ij hj kl hl same (by unfold Band; omega)
    unfold Band at z
    omega
  intro i hi
  have := b.bound i (by omega)
  have qe := bandOriented hm qb qu (by unfold q; omega) i hi
  unfold q at qe
  omega

/-- A fit to noisy data can use any values at all for the individual
    lags. Only the observed separation between two classes is relevant.
    All scores and errors can be scaled to integers on an arbitrary grid. -/
theorem robustBands {m : Nat} {p : Nat → Nat} (hm : 0 < m)
    (b : Shuffle (2*m+1) p)
    (obs : Nat → Nat → Int) (fit : Nat → Int) (low high err : Int)
    (gap : low + 2*err < high)
    (signal : ∀ x y, x ≤ 2*m → y ≤ 2*m → x ≠ y →
      (Band m x y → high ≤ obs x y) ∧ (¬ Band m x y → obs x y ≤ low))
    (good : ∀ i j, i < j → j ≤ 2*m →
      obs (p i) (p j) - err ≤ fit (j-i) ∧ fit (j-i) ≤ obs (p i) (p j) + err) :
    (∀ i, i ≤ 2*m → p i = i) ∨ (∀ i, i ≤ 2*m → p i = 2*m-i) := by
  apply twoBandReconstruction hm b
  intro i j k l ij hj kl hl same e
  have lt : i < j := by
    by_cases h : i = j
    · rw [h] at e
      unfold Band at e
      omega
    omega
  have i1 := b.bound i (by omega)
  have j1 := b.bound j (by omega)
  have k1 := b.bound k (by omega)
  have l1 := b.bound l (by omega)
  have yes := (signal (p i) (p j) (by omega) (by omega)
    (fun eq => absurd (b.inj i j (by omega) (by omega) eq) (by omega))).1 e
  by_cases h : Band m (p k) (p l)
  · exact h
  have no := (signal (p k) (p l) (by omega) (by omega)
    (fun eq => absurd (b.inj k l (by omega) (by omega) eq) (by omega))).2 h
  have hi := (good i j lt hj).1
  have lo := (good k l (by omega) hl).2
  rw [same] at hi
  omega

/-! Negative control when the consecutive-sampling promise is dropped.
    A finite cover is enough. No bound on hidden sampling gaps is assumed. -/

/-- For any stride, two of the first k+2 samples have the same color. -/
theorem collision (color : Nat → Nat) (k : Nat)
    (cap : ∀ i, color i ≤ k) (s : Nat) :
    ∃ i j, i < j ∧ j ≤ k+1 ∧ color (i*s) = color (j*s) := by
  apply Classical.byContradiction
  intro no
  have h : k+1 ≤ k := by
    apply packing (k+1) k (fun i => color (i*s)) (fun _ _ => cap _)
    intro i j hi hj same
    by_cases e : i = j
    · exact e
    by_cases lt : i < j
    · exact False.elim (no ⟨i,j,lt,hj,same⟩)
    exact False.elim (no ⟨j,i,by omega,hi,same.symm⟩)
  omega

/-- R(late, target) means agreement at the given precision. The sole
    premise besides a finite cover is that a pair in the same cell gives
    an approximate return at their difference, at every starting point. -/
theorem recurrence (R : Nat → Nat → Prop) (color : Nat → Nat) (k : Nat)
    (cap : ∀ i, color i ≤ k)
    (transfer : ∀ a b, a ≤ b → color a = color b → ∀ x, R (x+(b-a)) x)
    (x M : Nat) : ∃ y, M < y ∧ R y x ∧ y ≤ x+(k+1)*(M+1) := by
  obtain ⟨i,j,hij,hj,e⟩ := collision color k cap (M+1)
  have h := Nat.mul_le_mul_right (M+1) hij
  rw [Nat.succ_mul] at h
  have h' := Nat.mul_le_mul_right (M+1) hj
  exact ⟨x+(j*(M+1)-i*(M+1)),by omega,transfer _ _ (by omega) e x,by omega⟩

/-- Every order can be matched to the given precision along the very
    same orbit, by picking increasing but otherwise unrestricted indices. -/
theorem anyOrder (R : Nat → Nat → Prop) (color : Nat → Nat) (k : Nat)
    (cap : ∀ i, color i ≤ k)
    (transfer : ∀ a b, a ≤ b → color a = color b → ∀ x, R (x+(b-a)) x)
    (targets : Nat → Nat) :
    ∃ f : Nat → Nat, (∀ i, R (f i) (targets i)) ∧ (∀ i, f i < f (i+1)) := by
  let nxt := fun x M => Classical.choose (recurrence R color k cap transfer x M)
  have spec : ∀ x M, M < nxt x M ∧ R (nxt x M) x := by
    intro x M
    have h := Classical.choose_spec (recurrence R color k cap transfer x M)
    exact ⟨h.1,h.2.1⟩
  let f : Nat → Nat := fun i => Nat.rec (motive := fun _ => Nat) (nxt (targets 0) 0) (fun j v => nxt (targets (j+1)) v) i
  refine ⟨f,?_,fun i => (spec (targets (i+1)) (f i)).1⟩
  intro i
  cases i with
  | zero => exact (spec (targets 0) 0).2
  | succ j => exact (spec (targets (j+1)) (f j)).2

/-- Distance on a signed integer grid, rescalable to any rational grid. -/
def dist (x y : Int) : Int := if x ≤ y then y-x else x-y

/-- Intrinsic line-geometry certificate. There is no clock, step, lag,
    adjacency rule or initial permutation in this theorem. For one
    successful anchor the measured radii x are far enough apart that
    every competing line fit y has the same order up to reflection. -/
theorem lineOrder {n o : Nat} (ho : o < n) (e : Int) (he : 0 ≤ e)
    (D : Nat → Nat → Int) (x y : Nat → Int)
    (zero : x o = 0)
    (radii : ∀ i, i < n → x i = D o i ∧ 0 ≤ x i)
    (sep : ∀ i j, i < n → j < n → i ≠ j →
      x i + 2*e < x j ∨ x j + 2*e < x i)
    (near : ∀ i j, i < n → j < n → D i j ≤ dist (x i) (x j) + e)
    (fit : ∀ i j, i < n → j < n →
      D i j - e ≤ dist (y i) (y j) ∧ dist (y i) (y j) ≤ D i j + e) :
    (∀ i j, i < n → j < n → x i < x j → y i < y j) ∨
    (∀ i j, i < n → j < n → x i < x j → y j < y i) := by
  have radial : ∀ i, i < n →
      x i - e ≤ dist (y o) (y i) ∧ dist (y o) (y i) ≤ x i + e := by
    intro i hi
    rw [(radii i hi).1]
    exact fit o i ho hi
  have apart : ∀ i j, i < n → j < n → x i < x j →
      dist (y o) (y i) < dist (y o) (y j) := by
    intro i j hi hj lt
    have := sep i j hi hj (fun eq => absurd (congrArg x eq) (by omega))
    have := radial i hi
    have := radial j hj
    omega
  have positive : ∀ i, i < n → y i ≠ y o → 2*e < x i := by
    intro i hi ne
    have := sep o i ho hi (fun eq => ne (congrArg y eq.symm))
    have := (radii i hi).2
    omega
  have noSplit : ∀ i j, i < n → j < n → y i < y o → y o < y j → False := by
    intro i j hi hj il jr
    have a := positive i hi (by omega)
    have b := positive j hj (by omega)
    have c := (radial i hi).1
    have d := (radial j hj).1
    have f := near i j hi hj
    have g := (fit i j hi hj).2
    unfold dist at c d f g
    rw [if_neg (by omega)] at c
    rw [if_pos (by omega)] at d g
    split at f <;> omega
  by_cases h : ∀ i, i < n → y o ≤ y i
  · left
    intro i j hi hj lt
    have z := apart i j hi hj lt
    unfold dist at z
    rw [if_pos (h i hi), if_pos (h j hj)] at z
    omega
  have hr : ∀ i, i < n → y i ≤ y o := by
    intro i hi
    by_cases p : y i ≤ y o
    · exact p
    apply False.elim
    apply h
    intro j hj
    by_cases q : y o ≤ y j
    · exact q
    exact False.elim (noSplit j i hj hi (by omega) (by omega))
  right
  intro i j hi hj lt
  have z := apart i j hi hj lt
  have := hr i hi
  have := hr j hj
  unfold dist at z
  split at z <;> split at z <;> omega

end Chronology

#print axioms Chronology.reconstruction
#print axioms Chronology.ambiguity
#print axioms Chronology.twoBandReconstruction
#print axioms Chronology.robustBands
#print axioms Chronology.recurrence
#print axioms Chronology.anyOrder
#print axioms Chronology.lineOrder
