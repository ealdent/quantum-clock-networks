import Direction.Embedding

-- ClockRayFrameStep.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}

def turn (x : X → ℂ) (a : ℂ) := 1 - a⁻¹ • ray x

theorem balance (h : dot v v = dot w w) :
    dot (v-w) (v-w) = dot (v-w) v + conj (dot (v-w) v) := by
  rw [dual,dot_sub_r,dot_sub_r,dot_sub_l,dot_sub_l,h]
  ring

theorem different (h : dot v v = dot w w) (n : v ≠ w) :
    dot (v-w) v ≠ 0 := by
  intro e
  have g := balance h
  rw [e,map_zero,add_zero,dot_self,Complex.ofReal_eq_zero] at g
  exact n (sub_eq_zero.mp ((weight_zero _).mp g))

theorem update (x v : X → ℂ) (a : ℂ) :
    (turn x a) *ᵥ v = v - (a⁻¹ * dot x v) • x := by
  rw [turn,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    ray,Matrix.vecMulVec_mulVec,← smul_smul]
  congr 2
  ext i
  exact mul_comm _ _

theorem unit (e : dot x x = a + conj a) (n : a ≠ 0) : BasisChange (turn x a) := by
  have p : (ray x).conjTranspose = ray x := by
    rw [ray,Matrix.conjTranspose_vecMulVec,star_star]
  have q : ray x * ray x = (a + conj a) • ray x := by
    rw [ray,Matrix.vecMulVec_mul_vecMulVec,Matrix.vecMulVec_smul,← e]
    rfl
  have m : conj a ≠ 0 := by simpa using n
  have f : (conj a)⁻¹ * a⁻¹ * (a+conj a) = a⁻¹ + (conj a)⁻¹ := by
    field_simp
    ring
  rw [BasisChange,turn,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul,p,Complex.star_def,map_inv₀,sub_mul,one_mul,mul_sub,mul_one,
    Matrix.smul_mul,Matrix.mul_smul,q,smul_smul,smul_smul,f,add_smul]
  abel

theorem one_step (h : dot v v = dot w w) :
    ∃ U : Mat X, BasisChange U ∧ U *ᵥ v = w ∧
      ∀ x, dot v x = dot w x → U *ᵥ x = x := by
  by_cases n : v = w
  · exact ⟨1,UnitaryAverage.identity _,by rw [Matrix.one_mulVec,n],
      fun x _ => Matrix.one_mulVec x⟩
  have q := different h n
  refine ⟨_,unit (balance h) q,?_,?_⟩
  · rw [update,inv_mul_cancel₀ q,one_smul,sub_sub_cancel]
  intro x e
  rw [update,dot_sub_l x v w,e,sub_self,mul_zero,zero_smul,sub_zero]

end ClockNetwork.RayFrame
end

-- ClockRayFrameMatch.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}

theorem preserve (h : BasisChange U) (v w : X → ℂ) :
    dot (U *ᵥ v) (U *ᵥ w) = dot v w := by
  change star (U *ᵥ v) ⬝ᵥ (U *ᵥ w) = star v ⬝ᵥ w
  rw [Matrix.star_mulVec,← Matrix.dotProduct_mulVec,Matrix.mulVec_mulVec,
    show U.conjTranspose*U=1 from h,Matrix.one_mulVec]

theorem send (U : Mat X) (v : X → ℂ) :
    changeBasis U (ray v) = ray (U *ᵥ v) := by
  rw [changeBasis,ray,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,ray,Matrix.star_mulVec]

variable {f g : Y → X → ℂ}

omit [Fintype Y] in
theorem finite (p : ∀ i j, dot (f i) (f j) = dot (g i) (g j)) (s : Finset Y) :
    ∃ U : Mat X, BasisChange U ∧ ∀ i ∈ s, U *ᵥ (f i) = g i := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,UnitaryAverage.identity _,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨V,h,u⟩ := ih
    have d := (preserve h (f i) (f i)).trans (p i i)
    obtain ⟨U,e,a,b⟩ := one_step d
    refine ⟨_,UnitaryAverage.compose e h,?_⟩
    intro j q
    rw [← Matrix.mulVec_mulVec]
    rcases mem_insert.mp q with rfl|r
    · exact a
    refine (b _ ((preserve h _ _).trans ?_)).trans (u j r)
    rw [p,u _ r]

theorem gram :
    (∃ U : Mat X, BasisChange U ∧ ∀ i, U *ᵥ (f i) = g i) ↔
      (∀ i j, dot (f i) (f j) = dot (g i) (g j)) := by
  constructor
  · rintro ⟨U,h,u⟩ i j
    rw [← u i,← u j,preserve h]
  intro p
  obtain ⟨U,h,u⟩ := finite p univ
  exact ⟨U,h,fun i => u _ (mem_univ i)⟩

end ClockNetwork.RayFrame
end

-- ClockRayFrameObstruction.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {c : Y → ℂ}

def Same (f g : Y → X → ℂ) :=
  ∃ V : Mat X, BasisChange V ∧ ∀ i, changeBasis V (ray (f i)) = ray (g i)

def Compatible (f g : Y → X → ℂ) (c : Y → ℂ) :=
  (∀ i, Complex.normSq (c i) = 1) ∧
    ∀ i j, dot (f i) (f j) = conj (c i) * c j * dot (g i) (g j)

theorem align (p : Compatible f g c) : Same f g := by
  have e : ∀ i j, dot (f i) (f j) = dot (c i • g i) (c j • g j) := by
    intro i j
    rw [dot_scale_l,dot_scale_r,← mul_assoc,p.2]
  obtain ⟨V,h,a⟩ := (gram (g:=fun i => c i • g i)).mpr e
  refine ⟨V,h,fun i => ?_⟩
  rw [send,a,Quadrature.scaled,p.1 i,one_smul]

def view (f : Y → X → ℂ) (U : Mat X) (i : Y) := changeBasis U (ray (f i))

def rate (D : (Y → Mat X) → ℝ) (f g : Y → X → ℂ) (U : Mat X) :=
  (D (view f U) + 1 - D (view g U)) / 2

omit [Fintype Y] in
theorem obstruction (p : Same f g) {D : (Y → Mat X) → ℝ} (a : Continuous D) :
    ∃ U : Mat X, BasisChange U ∧ rate D f g U ≤ 1/2 := by
  obtain ⟨V,h,r⟩ := p
  have cont : Continuous (view f) := continuous_pi fun _ =>
    (continuous_id.mul continuous_const).mul continuous_id.matrix_conjTranspose
  obtain ⟨U,u,t⟩ := (UnitaryAverage.bases X).exists_isMinOn ⟨1,UnitaryAverage.identity X⟩
    (a.comp cont).continuousOn
  refine ⟨U,u,?_⟩
  have n : view g U = view f (U*V) := by
    funext i
    rw [view,← r,view]
    simp only [changeBasis,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have m : D (view f U) ≤ D (view f (U*V)) := t (UnitaryAverage.compose u h)
  rw [rate,n]
  linarith

end ClockNetwork.RayFrame
end

-- ClockRayFrameLaplacian.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {c : Y → ℂ}
variable {s : Finset Y} {i j : Y}

def Normal (f : Y → X → ℂ) := ∀ i, dot (f i) (f i) = 1

def Paired (f g : Y → X → ℂ) :=
  ∀ i j, Complex.normSq (dot (f i) (f j)) = Complex.normSq (dot (g i) (g j))

def loopValue (p : Equiv.Perm Y) (f : Y → X → ℂ) :=
  ∏ i, dot (f (p i)) (f i)

def degree (s : Finset Y) (f : Y → X → ℂ) (i : Y) :=
  if i ∈ s then ∑ j ∈ s, Complex.normSq (dot (f i) (f j)) else 1

def lap (s : Finset Y) (f g : Y → X → ℂ) : Mat Y :=
  fun i j => (if i = j then (degree s f i : ℂ) else 0) -
    (if i ∈ s ∧ j ∈ s then conj (dot (f i) (f j)) * dot (g i) (g j) else 0)

def mask (s : Finset Y) (f : Y → X → ℂ) : Mat Y :=
  fun i j => (if i = j then (degree s f i : ℂ) else 0) -
    (if i ∈ s ∧ j ∈ s then conj (dot (f i) (f j)) else 0)

omit [Fintype Y] in
theorem masked (u : Normal g) (s : Finset Y) (f : Y → X → ℂ) (i j : Y) :
    lap s f g i j = mask s f i j * dot (g i) (g j) := by
  by_cases e : i=j
  · subst j
    simp [lap,mask,u i]
  simp only [lap,mask,e,if_false,sub_mul,zero_mul,ite_mul]

theorem same_det (u : Normal f) (v : Normal g)
    (h : ∀ p, loopValue p f = loopValue p g) (s : Finset Y) :
    (lap s f f).det = (lap s f g).det := by
  rw [Matrix.det_apply,Matrix.det_apply]
  apply sum_congr rfl
  intro p _
  have k : ∏ i, dot (f (p i)) (f i) = ∏ i, dot (g (p i)) (g i) := h p
  simp only [masked u,masked v,prod_mul_distrib,k]

theorem equation (s : Finset Y) (f g : Y → X → ℂ) (c : Y → ℂ) (i : Y) :
    ((lap s f g) *ᵥ c) i = (degree s f i : ℂ) * c i -
      if i ∈ s then ∑ j ∈ s, conj (dot (f i) (f j)) * dot (g i) (g j) * c j else 0 := by
  simp only [Matrix.mulVec,dotProduct,lap,sub_mul,sum_sub_distrib,ite_mul,zero_mul]
  by_cases e : i ∈ s <;> simp [e]

end ClockNetwork.RayFrame
end

-- ClockRayFrameKernel.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {c : Y → ℂ}
variable {s : Finset Y} {i j : Y}

theorem singular (s : Finset Y) (q : s.Nonempty) (f : Y → X → ℂ) :
    (lap s f f).det = 0 := by
  let d (i : Y) : ℂ := if i ∈ s then 1 else 0
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨d,?_,?_⟩
  · intro h
    obtain ⟨i,p⟩ := q
    simpa [d,p] using congrFun h i
  funext i
  rw [equation]
  by_cases e : i ∈ s
  · simp only [degree,e,if_true,d,mul_one,Complex.ofReal_sum,Pi.zero_apply,
      sub_eq_zero]
    apply sum_congr rfl
    intro j p
    simp [p,Complex.normSq_eq_conj_mul_self]
  simp [degree,e,d]

theorem harmonic (h : lap s f g *ᵥ c = 0) (k : i ∈ s) :
    ∑ j ∈ s, conj (dot (f i) (f j)) * dot (g i) (g j) * c j =
      (degree s f i : ℂ) * c i := by
  have a := congrFun h i
  rw [equation,if_pos k,Pi.zero_apply,sub_eq_zero] at a
  exact a.symm

theorem supported (h : lap s f g *ᵥ c = 0) (e : c ≠ 0) :
    ∃ i ∈ s, c i ≠ 0 := by
  by_contra! z
  apply e
  funext i
  by_cases a : i ∈ s
  · exact z _ a
  simpa [equation,degree,a] using congrFun h i

theorem kernel (u : Normal f) (v : Normal g) (h : ∀ p, loopValue p f = loopValue p g)
    (q : s.Nonempty) : ∃ c : Y → ℂ, (∃ i ∈ s, c i ≠ 0) ∧ lap s f g *ᵥ c = 0 := by
  have d := (same_det u v h s).symm.trans (singular s q f)
  obtain ⟨c,e,p⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr d
  exact ⟨c,supported p e,p⟩

end ClockNetwork.RayFrame
end

-- ClockRayFrameSquare.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {c : Y → ℂ}
variable {s : Finset Y} {i j : Y}

theorem square (x y p q : ℂ) (h : Complex.normSq p = Complex.normSq q) :
    Complex.normSq (x*p-y*q) =
      Complex.normSq p*Complex.normSq x + Complex.normSq p*Complex.normSq y -
      2*(conj x*(conj p*q*y)).re := by
  rw [Complex.normSq_sub,Complex.normSq_mul,Complex.normSq_mul,← h]
  have g : conj (x * p * conj (y * q)) = conj x * (conj p * q * y) := by
    rw [map_mul,map_mul,starRingEnd_self_apply]
    ring
  rw [← g,Complex.conj_re]
  ring

def err (f g : Y → X → ℂ) (c : Y → ℂ) (i j : Y) :=
  Complex.normSq (c i * dot (f i) (f j) - c j * dot (g i) (g j))

theorem row (p : Paired f g) (h : lap s f g *ᵥ c = 0) (k : i ∈ s) :
    ∑ j ∈ s, err f g c i j =
    ∑ j ∈ s, Complex.normSq (dot (f i) (f j))*Complex.normSq (c j) -
    ∑ j ∈ s, Complex.normSq (dot (f i) (f j))*Complex.normSq (c i) := by
  have e : (conj (c i) * ((degree s f i : ℂ) * c i)).re =
      degree s f i * Complex.normSq (c i) := by
    rw [mul_left_comm,← Complex.normSq_eq_conj_mul_self,← Complex.ofReal_mul,
      Complex.ofReal_re]
  simp only [err,square _ _ _ _ (p _ _),sum_sub_distrib,sum_add_distrib,← mul_sum,
    ← Complex.re_sum,harmonic h k,e,← sum_mul]
  rw [degree,if_pos k]
  ring

theorem consistency (p : Paired f g) (h : lap s f g *ᵥ c = 0) :
    ∀ i ∈ s, ∀ j ∈ s, c i * dot (f i) (f j) = c j * dot (g i) (g j) := by
  have z : ∑ i ∈ s, ∑ j ∈ s, err f g c i j = 0 := by
    rw [sum_congr rfl (fun i k => row p h k)]
    rw [sum_sub_distrib,sub_eq_zero,sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [← dual (f i) (f j),Complex.normSq_conj]
  have e (i j : Y) : 0 ≤ err f g c i j := Complex.normSq_nonneg _
  have a := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun j _ => e i j))).mp z
  intro i hi j hj
  have b := (sum_eq_zero_iff_of_nonneg (fun j _ => e i j)).mp (a i hi) j hj
  exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp b)

end ClockNetwork.RayFrame
end

-- ClockRayFrameSeparate.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {c : Y → ℂ}
variable {s : Finset Y} {i j : Y}

theorem magnitude {u v p q : ℂ} (e : Complex.normSq p = Complex.normSq q)
    (a : u*p = v*q) (h : p ≠ 0) : ‖u‖ = ‖v‖ := by
  have d : ‖p‖ = ‖q‖ := by
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at e
    nlinarith [norm_nonneg p,norm_nonneg q]
  have b := congrArg norm a
  rw [norm_mul,norm_mul,← d] at b
  exact mul_right_cancel₀ (norm_ne_zero_iff.mpr h) b

def normalize (z : ℂ) := z / (‖z‖:ℂ)

theorem normalized (h : a ≠ 0) : Complex.normSq (normalize a) = 1 := by
  rw [normalize,Complex.normSq_div,Complex.normSq_ofReal,Complex.normSq_eq_norm_sq,← pow_two]
  exact div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr h))

theorem carry {u v p q k l : ℂ} (e : Complex.normSq p = Complex.normSq q)
    (a : u*p = v*q) (b : u = 0 → v = 0 → k*p = l*q) :
    (if u = 0 then k else normalize u) * p =
      (if v = 0 then l else normalize v) * q := by
  by_cases h : p = 0
  · have f : q = 0 := Complex.normSq_eq_zero.mp (e.symm.trans (by simp [h]))
    rw [h,f,mul_zero,mul_zero]
  have n := magnitude e a h
  have m : u = 0 ↔ v = 0 := by rw [← norm_eq_zero (a:=u),n,norm_eq_zero]
  by_cases z : u = 0
  · rw [if_pos z,if_pos (m.mp z)]
    exact b z (m.mp z)
  rw [if_neg z,if_neg (mt m.mpr z),normalize,normalize,n,div_mul_eq_mul_div,
    div_mul_eq_mul_div,a]

theorem parts (u : Normal f) (v : Normal g) (p : Paired f g)
    (h : ∀ t, loopValue t f = loopValue t g) (s : Finset Y) :
    ∃ d : Y → ℂ, (∀ i, Complex.normSq (d i) = 1) ∧
      ∀ i ∈ s, ∀ j ∈ s, d i * dot (f i) (f j) = d j * dot (g i) (g j) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|a
    · exact ⟨fun _ => 1,by simp⟩
    obtain ⟨c,⟨i,e,z⟩,q⟩ := kernel u v h a
    let t := s.filter (fun j => c j = 0)
    have r : t ⊂ s := by
      refine ⟨filter_subset _ _,fun k => z ?_⟩
      exact (mem_filter.mp (k e)).2
    obtain ⟨d,w,b⟩ := ih t r
    refine ⟨fun j => if c j = 0 then d j else normalize (c j),?_,?_⟩
    · intro j
      dsimp only
      split
      · exact w _
      · exact normalized (by assumption)
    intro j y k m
    apply carry (p j k) (consistency p q j y k m)
    exact fun x l => b j (mem_filter.mpr ⟨y,x⟩) k (mem_filter.mpr ⟨m,l⟩)

theorem compatible (u : Normal f) (v : Normal g) (p : Paired f g)
    (h : ∀ t, loopValue t f = loopValue t g) : ∃ c, Compatible f g c := by
  obtain ⟨d,a,b⟩ := parts u v p h univ
  refine ⟨d,a,fun i j => ?_⟩
  rw [mul_assoc,← b i (mem_univ i) j (mem_univ j),← mul_assoc,
    ← Complex.normSq_eq_conj_mul_self,a,Complex.ofReal_one,one_mul]

end ClockNetwork.RayFrame
end

-- ClockRayFrameInvariants.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {c : Y → ℂ}
variable {s : Finset Y} {i j : Y}

theorem transposition (u : Normal f) (i j : Y) :
    loopValue (Equiv.swap i j) f = (Complex.normSq (dot (f i) (f j)):ℂ) := by
  by_cases e : i = j
  · subst j
    simp [loopValue,u _]
  rw [loopValue,← prod_subset (subset_univ {i,j})]
  · rw [prod_pair e,Equiv.swap_apply_left,Equiv.swap_apply_right,
      Complex.normSq_eq_conj_mul_self,dual]
  intro k _ b
  simp at b
  rw [Equiv.swap_apply_of_ne_of_ne b.1 b.2,u k]

theorem invariant (p : BasisChange U) (t : Equiv.Perm Y) (f : Y → X → ℂ) :
    loopValue t (fun i => U *ᵥ f i) = loopValue t f :=
  prod_congr rfl fun _ _ => preserve p _ _

theorem phases (u : Normal f) (v : Normal g) (h : ∀ t, loopValue t f = loopValue t g) :
    ∃ c, Compatible f g c := by
  refine compatible u v ?_ h
  intro i j
  apply Complex.ofReal_injective
  rw [← transposition u,← transposition v,h]

theorem products (p : Compatible f g c) (t : Equiv.Perm Y) :
    loopValue t f = loopValue t g := by
  have e : ∏ i, conj (c (t i)) = ∏ i, conj (c i) :=
    Equiv.prod_comp t (fun i => conj (c i))
  simp only [loopValue,p.2,prod_mul_distrib,e]
  rw [← prod_mul_distrib]
  have h (i) : conj (c i) * c i = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self,p.1,Complex.ofReal_one]
  simp [h]

theorem characterization (u : Normal f) (v : Normal g) :
    (∃ c, Compatible f g c) ↔ ∀ t, loopValue t f = loopValue t g :=
  ⟨fun ⟨_,p⟩ => products p,phases u v⟩

end ClockNetwork.RayFrame
end

-- ClockRayFrameRead.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {c : Y → ℂ}
variable {s : Finset Y} {i j : Y}
open BinarySign (op mat)
variable {M : Operator (Y → X)} {p : Equiv.Perm Y}

def joint (A : Y → Mat X) : Mat (Y → X) :=
  fun x y => ∏ i, A i (x i) (y i)

def read (M : Operator (Y → X)) (A : Y → Mat X) :=
  probability M (joint A)

def chance (M : Operator (Y → X)) (f g : Y → X → ℂ) (U : Mat X) :=
  rate (read M) f g U

theorem read_continuous (M : Operator (Y → X)) : Continuous (read M) := by
  have c : Continuous (joint (Y:=Y) (X:=X)) := by
    refine continuous_matrix fun x y => ?_
    exact continuous_finset_prod _ fun i _ => (continuous_apply i).matrix_elem _ _
  exact Complex.continuous_re.comp (((continuous_const (y:=mat M)).mul c).matrix_trace)

theorem blocked (h : Same f g) (M : Operator (Y → X)) :
    ∃ U : Mat X, BasisChange U ∧ chance M f g U ≤ 1/2 :=
  obstruction h (read_continuous M)

theorem stopped (h : Compatible f g c) (M : Operator (Y → X)) :
    ∃ U : Mat X, BasisChange U ∧ chance M f g U ≤ 1/2 :=
  blocked (align h) M

theorem combine (f : Y → X → ℂ) (U : Mat X) :
    joint (view f U) = ray (tensor (fun i => U *ᵥ f i)) := by
  ext x y
  simp only [joint,view,send]
  simp only [ray,Matrix.vecMulVec_apply,Pi.star_apply,
    Complex.star_def,tensor,map_prod,prod_mul_distrib]

omit [Fintype Y] in
theorem still (u : Normal f) (h : BasisChange U) :
    Normal (fun i => U *ᵥ f i) := fun i => (preserve h _ _).trans (u i)

theorem tensor_weight (u : Normal f) : weight (tensor f) = 1 := by
  apply Complex.ofReal_injective
  rw [← dot_self,tensor_dot,Complex.ofReal_one]
  exact prod_eq_one fun i _ => u i

theorem prepared (u : Normal f) (h : BasisChange U) :
    State (joint (view f U)) := by
  rw [combine]
  exact ⟨ray_psd _,by rw [trace_ray,tensor_weight (still u h),Complex.ofReal_one]⟩

end ClockNetwork.RayFrame
end

-- ClockRayFrameContrast.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {c : Y → ℂ}
variable {s : Finset Y} {i j : Y}
open BinarySign (op mat)
variable {M : Operator (Y → X)} {p : Equiv.Perm Y}

def detector (V : Mat X) (a : ℂ) :=
  op ((2:ℂ)⁻¹ • (1 : Mat X) + (4:ℂ)⁻¹ • (a • V + (a • V).conjTranspose))

theorem hermitian (V : Mat X) (a : ℂ) : SymmetricOp (detector V a) := by
  apply BinarySign.symmetric
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one,Matrix.conjTranspose_add,Matrix.conjTranspose_conjTranspose,
    Complex.star_def,map_inv₀,map_inv₀,map_ofNat,map_ofNat,
    add_comm _ (a • V)]

theorem adjoint (V : Mat X) (x : X → ℂ) :
    dot x (V.conjTranspose *ᵥ x) = conj (dot x (V *ᵥ x)) := by
  rw [dual]
  change star x ⬝ᵥ (V.conjTranspose *ᵥ x) = star (V *ᵥ x) ⬝ᵥ x
  rw [Matrix.dotProduct_mulVec,Matrix.star_mulVec]

theorem answer (V : Mat X) (a : ℂ) (x : X → ℂ) :
    mean (detector V a) x = (weight x + (a * dot x (V *ᵥ x)).re) / 2 := by
  change (dot x (((2:ℂ)⁻¹ • (1 : Mat X) +
    (4:ℂ)⁻¹ • (a • V + (a • V).conjTranspose)) *ᵥ x)).re = _
  rw [Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec,
    Matrix.add_mulVec,dot_add_r,dot_scale_r,dot_scale_r,dot_add_r,adjoint,
    Matrix.smul_mulVec,dot_scale_r,dot_self]
  generalize a * dot x (V *ᵥ x) = z
  norm_num [Complex.mul_re,Complex.mul_im]
  ring

theorem contrast_bound (u : BasisChange V) (e : Complex.normSq a = 1) (x : X → ℂ) :
    |(a * dot x (V *ᵥ x)).re| ≤ weight x := by
  have w : weight (V *ᵥ x) = weight x := FrameShell.weight_eq (V:=V) u _
  have h := Readout.cauchy x (V *ᵥ x)
  have m : Complex.normSq (a * dot x (V *ᵥ x)) ≤ weight x * weight x := by
    rw [Complex.normSq_mul,e,one_mul]
    rwa [w] at h
  rw [Complex.normSq_apply] at m
  apply le_of_sq_le_sq _ (weight_nn _)
  rw [sq_abs]
  nlinarith [sq_nonneg (a * dot x (V *ᵥ x)).im]

theorem legal (u : BasisChange V) (e : Complex.normSq a = 1) :
    Effect (detector V a) := by
  refine ⟨hermitian V a,?_,?_⟩
  · intro x
    rw [answer]
    linarith [(abs_le.mp (contrast_bound u e x)).1]
  intro x
  rw [answer]
  linarith [(abs_le.mp (contrast_bound u e x)).2]

end ClockNetwork.RayFrame
end

-- ClockRayFramePermutation.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {c : Y → ℂ}
variable {s : Finset Y} {i j : Y}
open BinarySign (op mat)
variable {M : Operator (Y → X)} {p : Equiv.Perm Y}

def shuffle (X : Type) (p : Equiv.Perm Y) : Mat (Y → X) :=
  UnitaryAverage.relabel (fun x => x ∘ p)

def energy (Y : Type) [Fintype Y] (F : X → ℝ) (x : Y → X) := ∑ i, F (x i)

theorem moves (X : Type) [Fintype X] (p : Equiv.Perm Y) :
    BasisChange (shuffle X p) := by
  apply UnitaryAverage.permutation
  intro x y e
  funext i
  simpa using congrFun e (p.symm i)

theorem permutation (f : Y → X → ℂ) (p : Equiv.Perm Y) :
    shuffle X p *ᵥ tensor f = tensor (fun i => f (p.symm i)) := by
  funext x
  have e := Equiv.prod_comp p (fun i => f (p.symm i) (x i))
  simpa [Matrix.mulVec,dotProduct,shuffle,UnitaryAverage.relabel,tensor] using e

theorem overlap (f : Y → X → ℂ) (p : Equiv.Perm Y) :
    dot (tensor f) (shuffle X p *ᵥ tensor f) = loopValue p f := by
  rw [permutation,tensor_dot,loopValue]
  simpa using (Equiv.prod_comp p (fun i => dot (f i) (f (p.symm i)))).symm

omit [Fintype X] in
theorem fixed (F : X → ℝ) (p : Equiv.Perm Y) :
    ExchangeRead.Stationary (energy Y F) (shuffle X p) := by
  intro x y h
  have e : x ∘ p = y := by
    by_contra g
    simp [shuffle,UnitaryAverage.relabel,g] at h
  subst y
  exact (Equiv.sum_comp p (fun i => F (x i))).symm

theorem law {F : X → ℝ} (k : ExchangeRead.Stationary F U) (a : ℂ) :
    Commute (Epoch.law F) (mat (detector U a)) := by
  have h := Epoch.diagonal_law k
  have e := Epoch.diagonal_law (ρ:=U.conjTranspose) (F:=F) (by
    intro x y n
    apply Eq.symm
    apply k
    intro t
    simp [t] at n)
  rw [detector,BinarySign.matrix,Matrix.conjTranspose_smul]
  exact ((Commute.one_right (Epoch.law F)).smul_right ((2:ℂ)⁻¹)).add_right
    (((h.smul_right a).add_right (e.smul_right (star a))).smul_right ((4:ℂ)⁻¹))

theorem conserving (F : X → ℝ) (p : Equiv.Perm Y) (a : ℂ) :
    Commute (Epoch.law (energy Y F)) (mat (detector (shuffle X p) a)) :=
  law (fixed F p) a

end ClockNetwork.RayFrame
end

-- ClockRayFrameTest.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {c : Y → ℂ}
variable {s : Finset Y} {i j : Y}
open BinarySign (op mat)
variable {M : Operator (Y → X)} {p : Equiv.Perm Y}

def Fits (M : Operator (Y → X)) :=
  Effect M ∧ ∀ F : X → ℝ, Commute (Epoch.law (energy Y F)) (mat M)

def Beats (f g : Y → X → ℂ) :=
  ∃ M : Operator (Y → X), Fits M ∧
    ∀ U, BasisChange U → 1/2 < chance M f g U

theorem probability_eq (u : Normal f) (h : BasisChange U) (p : Equiv.Perm Y) (a : ℂ) :
    read (detector (shuffle X p) a) (view f U) =
      (1 + (a*loopValue p f).re)/2 := by
  rw [read,combine,prob_ray,answer,tensor_weight (still u h),overlap,invariant h]

theorem offset (u : Normal f) (v : Normal g) (h : BasisChange U)
    (p : Equiv.Perm Y) (a : ℂ) :
    chance (detector (shuffle X p) a) f g U =
      1/2 + (a*(loopValue p f - loopValue p g)).re/4 := by
  rw [chance,rate,probability_eq u h,probability_eq v h,mul_sub,Complex.sub_re]
  ring

theorem peak (n : a ≠ 0) : normalize (conj a) * a = (‖a‖:ℂ) := by
  have g : (‖a‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr n)
  rw [normalize,Complex.norm_conj,div_mul_eq_mul_div,← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq,Complex.ofReal_pow,div_eq_iff g,pow_two]

theorem advantage (u : Normal f) (v : Normal g) (e : loopValue p f ≠ loopValue p g) :
    ∃ M, Fits M ∧ ∀ U, BasisChange U →
      chance M f g U = 1/2 + ‖loopValue p f - loopValue p g‖/4 := by
  have n := sub_ne_zero.mpr e
  let a := normalize (conj (loopValue p f - loopValue p g))
  have one : Complex.normSq a = 1 := normalized (by
    intro z
    apply n
    simpa only [starRingEnd_self_apply,map_zero] using congrArg (starRingEnd ℂ) z)
  refine ⟨detector (shuffle X p) a,⟨legal (moves X p) one,fun F => conserving F p a⟩,?_⟩
  intro U h
  rw [offset u v h,peak n,Complex.ofReal_re]

theorem distinguishes (u : Normal f) (v : Normal g) (e : loopValue p f ≠ loopValue p g) :
    Beats f g := by
  obtain ⟨M,h,q⟩ := advantage u v e
  refine ⟨M,h,fun U k => ?_⟩
  rw [q U k]
  exact lt_add_of_pos_right _ (div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr e)) (by norm_num))

end ClockNetwork.RayFrame
end

-- ClockRayFrameResult.lean
noncomputable section
open scoped Classical
open Finset

namespace ClockNetwork.RayFrame
open Readout Resonance Register Offset Apparatus Grouped

open BinaryStates Selection
open CycleProbe (changeBasis)
open UnitaryAverage (BasisChange)
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {U V : Mat X} {v w x : X → ℂ} {a b : ℂ}
variable {f g : Y → X → ℂ} {c : Y → ℂ}
variable {s : Finset Y} {i j : Y}
open BinarySign (op mat)
variable {M : Operator (Y → X)} {p : Equiv.Perm Y}

theorem excludes (h : Same f g) : ¬ Beats f g := by
  rintro ⟨M,_,w⟩
  obtain ⟨U,u,e⟩ := blocked h M
  exact (w U u).not_ge e

theorem exact_test (u : Normal f) (v : Normal g) :
    Beats f g ↔ ∃ p, loopValue p f ≠ loopValue p g := by
  constructor
  · intro h
    by_contra! e
    obtain ⟨_,w⟩ := phases u v e
    exact excludes (align w) h
  rintro ⟨_,e⟩
  exact distinguishes u v e

theorem equality (u : Normal f) (v : Normal g) :
    Same f g ↔ ∃ c, Compatible f g c := by
  constructor
  · intro h
    apply phases u v
    by_contra! e
    exact excludes h ((exact_test u v).mpr e)
  rintro ⟨_,a⟩
  exact align a

theorem criterion (u : Normal f) (v : Normal g) :
    Beats f g ↔ ¬ Same f g := by
  constructor
  · intro h p
    exact excludes p h
  rw [equality u v,characterization u v,exact_test u v]
  simp

theorem blind (f g : Y → X → ℂ) :
    ∃ M : Operator (Y → X), Fits M ∧ ∀ U, chance M f g U = 1/2 := by
  have h := UnitaryAverage.baseline (Y → X)
  refine ⟨UnitaryAverage.blind _,⟨Storage.yes_effect h.1,fun _ => h.2 _⟩,?_⟩
  intro U
  simp [chance,rate,read,probability,UnitaryAverage.blind,op]

def Mirror (f g : Y → X → ℂ) :=
  ∀ i j, dot (g i) (g j) = conj (dot (f i) (f j))

theorem reflected (e : Mirror f g) (p : Equiv.Perm Y) :
    loopValue p g = conj (loopValue p f) := by
  simp only [loopValue,e _,map_prod]

theorem sign (u : Normal f) (v : Normal g) (e : Mirror f g) :
    Beats f g ↔ ∃ p, (loopValue p f).im ≠ 0 := by
  rw [exact_test u v]
  apply exists_congr
  intro p
  rw [reflected e]
  simp [Complex.ext_iff,eq_neg_iff_add_eq_zero]

end ClockNetwork.RayFrame
end
