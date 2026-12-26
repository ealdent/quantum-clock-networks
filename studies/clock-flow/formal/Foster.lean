import ClockFlow.Products

/-! If all physical off-diagonal links are testable, the survival of
one zero mode in each of two single-link tests suffices. The trace
calculation is the signed version of the effective-resistance sum. -/
noncomputable section
namespace ClockFlow.Bonds
open Finset Complex
open scoped ComplexConjugate
variable {P V : Type*} [Fintype P] [DecidableEq V] {L : Law V} {E : P → Bond V}
    {d : P → V → ℂ}

def delta (e : Bond V) (x : V → ℂ) := x e.b-x e.a

def Complete (L : Law V) (E : P → Bond V) :=
  ∀ x : V → ℂ, L x = ∑ i,
    ((conj (E i).g * delta (E i) x) • (Pi.single (E i).b 1 : V → ℂ) -
     ((E i).g * delta (E i) x) • (Pi.single (E i).a 1 : V → ℂ))

def Network (L : Law V) (E : P → Bond V) :=
  ∀ x : V → ℂ, L x = ∑ i, delta (E i) x • ((E i).g • dip (E i))

theorem Complete.network (h : Complete L E) (c : ∀ i, Drop L (E i) (d i)) :
    Network L E := by
  intro x
  rw [h x]
  apply sum_congr rfl
  intro i _
  rw [(c i).real,smul_smul,dip,smul_sub,mul_comm (delta (E i) x)]

variable [Fintype V]

theorem Network.rigid (g : Network L E) (h : Simple L) {x : V → ℂ}
    (q : ∀ i, x (E i).a = x (E i).b) (v w : V) : x v = x w := by
  apply h.only
  rw [g x]
  exact sum_eq_zero fun i _ => by rw [delta,q i,sub_self,zero_smul]

theorem Network.interpolate (g : Network L E) (h : Simple L)
    (k : ∀ i, L (d i) = (E i).g • dip (E i)) (x : V → ℂ) (o v : V) :
    x v = x o + ∑ i, delta (E i) x * (d i v - d i o) := by
  have p : L (x - ∑ i, delta (E i) x • d i) = 0 := by
    rw [map_sub,g x,map_sum]
    simp only [map_smul,k,sub_self]
  have q := h.only _ p v o
  simp only [Pi.sub_apply,sum_apply,Pi.smul_apply,smul_eq_mul] at q
  simp only [mul_sub,sum_sub_distrib]
  linear_combination q

theorem trace_edge (e : Bond V) (d : V → ℂ) (o : V) :
    ∑ v, delta e (Pi.single v 1) * (d v - d o) = delta e d := by
  simp [delta,Pi.single_apply,sub_mul,sum_sub_distrib]

/-- No positivity of the links is used. -/
theorem foster (g : Network L E) (h : Simple L) (o : V)
    (k : ∀ i, L (d i) = (E i).g • dip (E i)) :
    (Fintype.card V : ℂ) = 1 + ∑ i, delta (E i) (d i) := by
  have p := sum_congr (s₁ := univ) rfl fun v _ => g.interpolate h k (Pi.single v 1) o v
  rw [sum_add_distrib,sum_comm (f := fun v i => delta (E i) (Pi.single v 1) * (d i v-d i o))] at p
  simp only [trace_edge,Pi.single_eq_same,sum_pi_single,mem_univ,if_true,sum_const,
    nsmul_eq_mul,card_univ,mul_one] at p
  exact p

theorem link_count (g : Network L E) (h : Simple L) (o : V)
    (c : ∀ i, Drop L (E i) (d i)) :
    Fintype.card V = Fintype.card P + 1 := by
  have p := foster g h o (fun i => (c i).eqn)
  have q (i) : delta (E i) (d i) = 1 := by rw [delta,(c i).start,(c i).finish,sub_zero]
  simp only [q,sum_const,card_univ,nsmul_eq_mul,mul_one,add_comm (1:ℂ)] at p
  exact_mod_cast p

def coords (E : P → Bond V) (o : V) : (V → ℂ) →ₗ[ℂ] (ℂ × (P → ℂ)) where
  toFun x := (x o,fun i => delta (E i) x)
  map_add' _ _ := by ext <;> simp [delta]; ring
  map_smul' _ _ := by ext <;> simp [delta,mul_sub]

theorem Network.all_drops (g : Network L E) (h : Simple L) (o : V)
    (n : Fintype.card V = Fintype.card P + 1) :
    Function.Bijective (coords E o) := by
  have inj : Function.Injective (coords E o) := by
    intro x y e
    have a : x o = y o := congrArg Prod.fst e
    have b (i) : delta (E i) x = delta (E i) y := congrFun (congrArg Prod.snd e) i
    have p : ∀ i, (x-y) (E i).a = (x-y) (E i).b := by
      intro i
      have e' := b i
      simp only [Pi.sub_apply,delta] at *
      linear_combination -e'
    funext v
    have w := g.rigid h p v o
    simpa [a,sub_eq_zero] using w
  have ranks : Module.finrank ℂ (V → ℂ) = Module.finrank ℂ (ℂ × (P → ℂ)) := by
    simp [Module.finrank_prod,n,add_comm]
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ranks).mp inj⟩

end ClockFlow.Bonds
