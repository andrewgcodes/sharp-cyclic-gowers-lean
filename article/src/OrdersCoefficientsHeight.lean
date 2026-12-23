import OrdersCoefficientsReflect
import OrdersReturnProb
import DenomExactGrowth

/-! The dyadic density n and bit budget m are independent. Sources in the
rational conclusion are actual labels or input columns. In the integral
conclusion all those columns may be divided by one bounded integer. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {k m d b n t j : ℕ}

def source (A : H → Prop) (q : H → V) (P : Fin d → V) (x : V) :=
  (∃ y, A y ∧ q y = x) ∨ ∃ i, P i = x

def RationalAt (k C : ℕ) : Prop :=
  ∀ {n m d t : ℕ}, 2 ≤ n → n ≤ m → d ≤ m →
    ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (B : Balls V), Short.Lift.Stable B →
    ∀ (A : H → Prop) (q : H → V) (P : Fin d → V), symbols A q ≤ 2^m →
      eps n ≤ pr (event (k := k) A q (Thick B t (RBox m P))) →
      ∃ (S : H → Prop) (r : ℕ) (U : Fin r → V), (∀ x, S x → A x) ∧ eps (C*n) ≤ pr S ∧
        r ≤ m^C ∧ (∀ i, source A q P (U i)) ∧
        ∀ x, S x → Thick B (m^C*t) (RBox (m^C) U) (q x)

def IntegralAt (k C : ℕ) : Prop :=
  ∀ {n m d t : ℕ}, 2 ≤ n → n ≤ m → d ≤ m →
    ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (B : Balls V), Short.Lift.Stable B →
    ∀ (A : H → Prop) (q : H → V) (P : Fin d → V), symbols A q ≤ 2^m →
      eps n ≤ pr (event (k := k) A q (Thick B t (IBox m P))) →
      ∃ (S : H → Prop) (r N : ℕ) (U : Fin r → V), (∀ x, S x → A x) ∧ eps (C*n) ≤ pr S ∧
        r ≤ m^C ∧ 0 < N ∧ N ≤ 2^(m^C) ∧ (∀ i, source A q P (U i)) ∧
        ∀ x, S x → Thick B (m^C*t) (IBox (m^C) (fun i => (N:ℚ)⁻¹ • U i)) (q x)

def RationalHeight (k : ℕ) := ∃ C, 1 ≤ C ∧ RationalAt k C
def IntegralHeight (k : ℕ) := ∃ C, 1 ≤ C ∧ IntegralAt k C

omit [AddCommGroup H] [AddCommGroup V] in
lemma symbols_mono {A S : H → Prop} {q : H → V} (hs : ∀ x, S x → A x) :
    symbols S q ≤ symbols A q := by
  apply card_le_card
  apply image_mono
  intro x hx
  exact mem_filter.mpr ⟨mem_univ _,hs x (mem_filter.mp hx).2⟩

theorem mark (A : H → Prop) (q : H → V) (B : Balls V) (P : Fin d → V)
    (hn : 1 ≤ n) (h : eps n ≤ pr (event (k := k) A q (Thick B t (IBox b P)))) :
    ∃ S : H → Prop, (∀ x, S x → A x) ∧ eps (2*n) ≤ pr S ∧
      ∀ {j : ℕ} (T : H → Prop), (∀ x, T x → S x) → eps j ≤ pr T →
        eps ((j+2*n)*2^k) ≤ pr (event (k := k) T q (Thick B (2^k*t) (IBox (b+k) P))) := by
  let E := event (k := k) A q (Thick B t (IBox b P))
  let S x := eps (2*n) ≤ pr (fun u => E (u,x))
  have hS := Return.many (fun x u => E (u,x)) hn
    (h.trans_eq (Completion.iso (Equiv.prodComm H (Fin k → H)) E).symm)
  refine ⟨S,?_,hS,?_⟩
  · intro x hx
    obtain ⟨u,hu⟩ := Cube.pr_exists ((eps_pos _).trans_le hx)
    simpa only [slot,Gowers.vertex_empty] using hu.1 ∅
  · intro j T ht hp
    have hd : eps (j+2*n) ≤ pr (fun x : Params k H => E x ∧ T x.2) := by
      rw [← Completion.iso (Equiv.prodComm H (Fin k → H))]
      exact Return.join T (fun x u => E (u,x) ∧ T x) hp (fun x hx =>
        (ht x hx).trans (Cube.pr_mono fun _ he => ⟨he,hx⟩))
    rw [eps_pow]
    exact (pow_le_pow_left₀ (eps_pos _).le hd _).trans (reflect_integral A T q B P)

namespace Upgrade

def rate (k : ℕ) := 4*2^(k+1)
def size (k m : ℕ) := rate k*m + (m+(k+1))
def width (k c m : ℕ) := size k m ^ c
def cost (k c m : ℕ) := liftCost k (width k c m + m) (width k c m * 2^(k+1)) (2^(k+1))
def bits (k c m : ℕ) := liftBits k (width k c m + m) (width k c m)

lemma liftBits_mono {r r' : ℕ} (hr : r ≤ r') : liftBits k r b ≤ liftBits k r' b := by
  have h : rowBudget (k+1) r b ≤ rowBudget (k+1) r' b := by unfold rowBudget; omega
  have h' : Denom.rowBits (rowBudget (k+1) r b) ≤ Denom.rowBits (rowBudget (k+1) r' b) := by
    unfold Denom.rowBits
    omega
  unfold liftBits Denom.projectedBits
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h) (Nat.add_le_add h
    (Nat.add_le_add (Nat.pow_le_pow_left h' _) (Nat.add_le_add h h)))

lemma small (k c : ℕ) :
    Growth (fun m => width k c m + m + cost k c m + bits k c m) := by
  have w : Growth (width k c) :=
    (((Growth.const (rate k)).mul Growth.base).add
      (Growth.base.add (Growth.const (k+1)))).pow c
  have r := w.add Growth.base
  have f := w.mul (Growth.const (2^(k+1)))
  have s : Growth (cost k c) := f.add
    (r.mul (((Growth.const (2^(k+1))).mul f).add (Growth.const (2^(k+1)))))
  have a : Growth (fun m => rowBudget (k+1) (width k c m + m) (width k c m)) :=
    ((((Growth.const (2^(k+1)+1)).mul (w.add (Growth.const 1))).add r).add (Growth.const 2))
  have p := ((Growth.const 9).mul a).add (((Growth.const 9).mul a).add (Growth.const 8))
  exact (r.add s).add (((Growth.const (exponentBits k)).mul a).add
    (a.add ((p.pow 5).add (a.add a))))

end Upgrade

#print axioms mark
#print axioms Upgrade.small
end Cyclic.Orders.Coefficients
end
