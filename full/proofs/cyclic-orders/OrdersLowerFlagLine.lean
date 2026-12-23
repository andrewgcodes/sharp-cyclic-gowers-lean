import OrdersLowerFlagDefs
import OrdersLowerFlagWeight
import OrdersGowersFlagFourth
import OrdersGramPairFlag
import OrdersLowerExactFourRows
import OrdersWeylGridFlag

/-! Turn a heavy derivative frequency into an asymmetric Weyl test,
varying one step and keeping all other labels fixed. -/
noncomputable section
namespace Cyclic.Orders.Flag.Local
open Finset Gowers NearFour NearFour.Exact
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m d r n N : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
  {Z : ZMod p → Vec m} {f : ZMod p → ℂ} {T : Tensor r m}
  {s : X p r} {E : X p r → Prop} {ξ : X p r → ZMod p}

def jBits (N : ℕ) := 32*N
def kBits (N : ℕ) := 8*jBits N+5
def bBits (N : ℕ) := 2*(8*jBits N)+4
def outer (N : ℕ) := 25*kBits N+bBits N
def qBits (n r N : ℕ) := (12*(n+1+r+2)+bBits N)*2^r

omit [NeZero p] in
lemma labels_update (Z : ZMod p → Vec m) (s h : X p r) (i : Fin r) (a : ZMod p) :
    (fun j => edge Z (s j) (Function.update h i a j)) =
      Function.update (fun j => edge Z (s j) (h j)) i (edge Z (s i) a) := by
  funext j
  by_cases hj : j = i
  · subst j
    rw [Function.update_self,Function.update_self]
  rw [Function.update_of_ne hj,Function.update_of_ne hj]

theorem line_test (hf : Bdd f) (hh : Packet n f γ χ Z T s E ξ) (hs : StableGrid n Z)
    (hc : n+r+3 ≤ N) (hd : m+d ≤ 2^N)
    (h : X p r) (i : Fin r) (hp : eps (n+r+2) ≤ Cube.pr (fun x => E (Function.update h i x)))
    (z : ℕ) (l x : Vec m) (hl : smallActive γ χ (eps (outer N+z)) l)
    (hx : smallActive γ χ (eps (outer N)) x) :
    DenomGrid.Near (2^bBits N) (eps z) (skew T i l x (fun j => edge Z (s j) (h j))) := by
  let V := T.toLinearMap (fun j => edge Z (s j) (h j)) i
  let g := fun a => der f (Function.update h i a)
  have hw := ProductKernel.good_kernel (by unfold kBits;omega : 2 ≤ kBits N)
    (hd.trans (Nat.pow_le_pow_right (by decide) (by unfold kBits jBits;omega))) (Fin.append γ χ)
  have hits : ∀ a, E (Function.update h i a) → eps (2*n) ≤
      energy γ χ (jBits N) (g a) (V (edge Z (s i) a)) := by
    intro a ha
    have h₁ := hh.heavy _ ha
    have h₂ := hh.tracks _ ha
    rw [labels_update] at h₂
    apply le_trans _ (energy_single (g a) h₂ (by unfold jBits;omega : n ≤ jBits N))
    rw [two_mul,Return.eps_add,← sq]
    exact pow_le_pow_left₀ (eps_pos _).le h₁ 2
  have hle : n ≤ n+r+2 := by omega
  obtain ⟨b,u,hb,hu,hbias⟩ := guarded (by omega : 2 ≤ n+r+2)
    (PairProof.lift_up hh.lifts hle) (PairProof.stable_up hs hle) hh.char hw
    (g := g) (fun _ => der_bound hf _) (by unfold jBits;omega : 12*(n+r+2)+2*n+1 ≤ jBits N)
    (by unfold kBits jBits;omega) V (s i) hp hits
  obtain ⟨a,ha,ha',rfl⟩ := hl
  obtain ⟨v,hv,hv',rfl⟩ := hx
  exact Gram.approx h i V.flip (j := jBits N) (by unfold jBits;omega)
    le_rfl (by unfold kBits;omega) hw hf hb hu hbias z
    (HallProof.joined ha ha') (HallProof.joined hv hv')

theorem promoted (hf : Bdd f) (hh : Packet n f γ χ Z T s E ξ) (hs : StableGrid n Z)
    (hn : 2 ≤ n) (hc : n+r+3 ≤ N) (hd : m+d ≤ 2^N) :
    ∃ F, (∀ h, F h → E h) ∧ eps (n+1+1) ≤ Cube.pr F ∧
      ∀ z : ℕ, ∀ h, F h → ∀ i l x y,
        smallActive γ χ (eps (outer N+z)) l → smallActive γ χ (eps (outer N)) x →
        (∀ j, y j = edge Z (s j) (h j) ∨ smallActive γ χ (eps (outer N)) (y j)) →
        DenomGrid.Near (2^qBits n r N) (2^r * eps z) (skew T i l x y) := by
  obtain ⟨U,hU,hden,hu⟩ := Grid.trim hh.popular
  have hle : n ≤ n+1 := by omega
  obtain ⟨F,hF,hden',ha⟩ := Grid.uniform (b := bBits N) (T := T) (s := s) (χ := χ)
    (hn.trans hle) (PairProof.lift_up hh.lifts hle) (PairProof.stable_up hs hle) hh.char
    hden (le_refl (eps (outer N))) (eps_le (by unfold outer kBits bBits jBits;omega))
  exact ⟨F,fun h hh => hU h (hF h hh),hden',fun z =>
    ha _ _ (eps_pos z).le (fun h he i => line_test hf hh hs hc hd h i (hu h he i) z)⟩

#print axioms line_test
#print axioms promoted
end Cyclic.Orders.Flag.Local
end
