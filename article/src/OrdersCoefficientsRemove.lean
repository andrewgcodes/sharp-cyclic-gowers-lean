import OrdersCoefficientsPeel

/-! Remove all prefix tags, keeping the coefficient bits and the cost
radius in a separate budget from the density. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact Ordered
open Return (Steps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {s r m c : ℕ}

lemma peel_all (h : Capture s) (hm : m+r = s+1) : ∃ c : ℕ, 1 ≤ c ∧ PeelAt m r c := by
  induction r generalizing m with
  | zero => exact ⟨1,le_rfl,peel_zero m⟩
  | succ r ih =>
    obtain ⟨c,_,hc⟩ := ih (m := m+1) (by omega)
    obtain ⟨C,_,hC⟩ := h
    exact peel_step (by omega) hC hc

def RemoveAt (k c : ℕ) : Prop :=
  ∀ {n l d t : ℕ}, 2 ≤ n → n ≤ l → d ≤ l →
    ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (B : Balls V), Short.Lift.Stable B →
    ∀ (P : Steps k H → Prop) (F g : Steps k H → V) (W : Fin d → V) (L : V → Prop),
      symbols P F ≤ 2^l → (∀ i, L (W i)) → (∀ z, P z → L (F z)) →
      eps n ≤ pr P → lines n (Thick B t (RBox l W)) P F →
      D k n g → (∀ z, P z → Thick B t (RBox l W) (F z - g z)) →
      ∃ (a : ℕ) (U : Fin a → V), a ≤ l^c ∧ (∀ i, L (U i)) ∧
        eps (c*n) ≤ pr (fun z => P z ∧ Thick B (l^c*t) (RBox (l^c) U) (F z))

lemma remove (h : Capture s) : ∃ c : ℕ, 1 ≤ c ∧ RemoveAt (s+1) c := by
  obtain ⟨c,hc,hp⟩ := peel_all (m := 0) (r := s+1) h (by omega)
  refine ⟨c,hc,?_⟩
  intro n l d t hn hl hd H V _ _ _ _ B hB P F g W L hsy hw hL hpr hF hg hfit
  have pad (Q : Steps (s+1) H → Prop) :
      pr (fun a : Steps 0 H × Steps (s+1) H => Q a.2) = pr Q := by
    rw [Cube.pr_pair (fun (_ : Steps 0 H) z => Q z),Law.avg_const]
  have hsy' : symbols (fun x : Steps 0 H × Steps (s+1) H => P x.2) (fun x => F x.2) ≤ 2^l :=
    (symbols_in (D := P) (g := F) (fun x hx => ⟨x.2,hx,rfl⟩)).trans hsy
  obtain ⟨a,U,ha,hu,hh⟩ := hp hn hl hd B hB (fun _ => P) (fun _ => F) (fun _ => g) W L
    hsy' hw (fun _ => hL) (hpr.trans_eq (pad P).symm)
    ⟨fun _ i => Fin.elim0 i,fun _ => hF⟩ (fun _ => hg) (fun _ => hfit)
  exact ⟨a,U,ha,hu,hh.trans_eq (pad (fun z => P z ∧ Thick B (l^c*t) (RBox (l^c) U) (F z)))⟩

def ChainAt (k c : ℕ) : Prop :=
  ∀ {n m d t : ℕ}, 2 ≤ n → n ≤ m → d ≤ m →
    ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (B : Balls V), Short.Lift.Stable B → ∀ (F : Row k H V) (P : Fin d → V),
      symbols (fun _ => True) F ≤ 2^m → chain (combined B t m P) k n F →
      ∃ (a : ℕ) (U : Fin a → V) (g : Row k H V), a ≤ m^c ∧
        (∀ i, source (fun _ => True) F P (U i)) ∧ D k (c*n) g ∧
        ∀ z, Thick B (m^c*t) (RBox (m^c) U) (F z - g z)

def ChainReturn (k : ℕ) := ∃ c : ℕ, 1 ≤ c ∧ ChainAt k c

namespace Reduction
def size (k a m : ℕ) := (a+3^k)*m
def width (k a b m : ℕ) := size k a m ^ b
def big (k a b m : ℕ) := (b*a)*m + (m + width k a b m * 3^k) + width k a b m
def budget (k a b c m : ℕ) := big k a b m ^ c * width k a b m

lemma growth (k a b c : ℕ) : Growth (budget k a b c) := by
  have h := Growth.base
  have w : Growth (width k a b) := ((Growth.const (a+3^k)).mul h).pow b
  have g : Growth (big k a b) :=
    (((Growth.const (b*a)).mul h).add (h.add (w.mul (Growth.const (3^k))))).add w
  exact (g.pow c).mul w

end Reduction

#print axioms remove
end Cyclic.Orders.Coefficients
end
