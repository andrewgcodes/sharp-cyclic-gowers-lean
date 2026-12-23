import OrdersCoefficientsRationalNet
import OrdersCoefficientsPad

/-! With the partner and the prototype fixed, the first local model
has one common coordinate table on the entire retained set. -/
noncomputable section
namespace Cyclic.Orders.Coefficients.Shared
open Finset Sharp Denom.Exact Ordered
open scoped Classical BigOperators
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
variable {m r t L n d e k c : ℕ} {A : Finset V} {P : Fin e → V} {B : Balls V}

omit [AddCommGroup H] [Module ℚ V] in
lemma five (hl : 2 ≤ L) {F G J T X Y Z W : Tab m r H V}
    (h : Err m r n (Thick B t (RBox L P)) (F+G-J-T))
    (hx : Err m r n (Thick B t (RBox L P)) (F-X))
    (hy : Err m r n (Thick B t (RBox L P)) (G-Y))
    (hz : Err m r n (Thick B t (RBox L P)) (J-Z))
    (hw : Err m r n (Thick B t (RBox L P)) (T-W)) :
    Err m r (5*n) (Thick B (5*t) (RBox (8*L) P)) (X+Y-Z-W) := by
  have h1 := hx.add (S := Thick B (t+t) (RBox (L+L+1) P)) hy (fun _ _ => thick_add)
  have h2 := hz.add (S := Thick B (t+t) (RBox (L+L+1) P)) hw (fun _ _ => thick_add)
  have h3 := h1.sub (S := Thick B (t+t+(t+t)) (RBox (L+L+1+(L+L+1)+1) P)) h2
    (fun _ _ => thick_diff)
  have h4 := h.sub (S := Thick B (t+(t+t+(t+t))) (RBox (L+(L+L+1+(L+L+1)+1)+1) P)) h3
    (fun _ _ => thick_diff)
  rw [show F+G-J-T-((F-X+(G-Y))-(J-Z+(T-W))) = X+Y-Z-W by abel] at h4
  exact h4.mono (by omega) (fun _ h => h.mono (by omega) (fun _ h => h.mono (by omega)))

def room (c L : ℕ) := (8*L)^c
def rad (c L : ℕ) := Net.bound (room c L)*(room c L*5)
def budget (c L : ℕ) := L+Net.bound (room c L)+1 + (1+rad c L) + room c L
def rate (c : ℕ) := 1+c*5

lemma growth (c : ℕ) : Growth (budget c) := by
  have h := Growth.base
  have z : Growth (room c) := ((Growth.const 8).mul h).pow c
  have h₀ : Growth (fun L => Net.bound (room c L)) := by
    have g : Growth (fun L => Net.input (room c L)) :=
      (Growth.const 3).mul ((z.add z).add (Growth.const 1))
    exact g.add ((((g.pow 5).add (Growth.const 1)).pow 17).pow 42)
  have h₁ := h₀.mul (z.mul (Growth.const 5))
  exact ((((h.add h₀).add (Growth.const 1)).add ((Growth.const 1).add h₁)).add z)

theorem first (h : PairAt m r c)
    (hn : 2 ≤ n) (hl : n ≤ L) (hb : Short.Lift.Stable B)
    (X : H → Tab m r H (Fin L → ℚ)) (M : H → (Fin L → ℚ) →ₗ[ℚ] V)
    (F : H → Tab m r H V)
    (hx : ∀ a p x z, Short.SmallVec (2^L) (X a p x z)) (hm : ∀ a, Columns L A (M a))
    (hfit : ∀ a, Err m r n (Thick B t (RBox L P))
      (F a - fun p x z => M a (X a p x z)))
    (G : Tab m r H V) {T : Tab m r H (Fin d → ℚ)} {N : (Fin d → ℚ) →ₗ[ℚ] V}
    (hd : d ≤ L) (hT : Code m r n L T)
    (hg : Err m r n (Thick B t (RBox L P)) (G - fun p x z => N (T p x z)))
    {a b : H} (hp : Err m r n (Thick B t (RBox L P)) (F a + F b - F (a+b) - G))
    {W : Fin k → V}
    (hgood : Good B (room c L * (5*t)) (room c L) P
      (Net.bound (room c L) * (room c L * (5*t))) (Net.bound (room c L)) W
      (M a) (M b) (M (a+b))) :
    ∃ D : (Fin d → ℚ) →ₗ[ℚ] V, Columns (budget c L) A D ∧
      Err m r (rate c*n) (Thick B (budget c L*t) (RBox (budget c L) (Fin.append P W)))
        (F a - fun p x z => D (T p x z)) := by
  have hf := five (hn.trans hl) hp (hfit a) (hfit b) (hfit (a+b)) hg
  have ht : L ≤ 8*L := by omega
  obtain ⟨D,hD,he⟩ := h (n := 5*n) (L := 8*L) (by omega) (by omega) ht (hd.trans ht)
    B hb A P W (M a) (M b) (M (a+b)) N ((hm a).mono ht) (X a) (X b) (X (a+b)) T
    (fun _ _ _ => (hx a _ _ _).bits_mono ht) (fun _ _ _ => (hx b _ _ _).bits_mono ht)
    (fun _ _ _ => (hx (a+b) _ _ _).bits_mono ht) (fun _ _ _ => (hT.2.2 _ _ _).bits_mono ht)
    hf hgood
  refine ⟨D,hD.mono (Nat.le_add_left _ _),?_⟩
  have hh := (hfit a).add (S := Thick B
    (t + Net.bound (room c L)*(room c L*(5*t))) (RBox (L+Net.bound (room c L)+1) (Fin.append P W)))
    he (fun _ _ => thick_pair)
  change Err _ _ _ _ (F a - (fun p x z => M a (X a p x z)) +
    ((fun p x z => M a (X a p x z)) - fun p x z => D (T p x z))) at hh
  rw [sub_add_sub_cancel] at hh
  exact hh.mono (by rw [rate,add_mul,one_mul,mul_assoc])
    (fun _ hu => hu.mono (by
      rw [show t + Net.bound (room c L)*(room c L*(5*t)) = (1+rad c L)*t by unfold rad; ring]
      exact Nat.mul_le_mul_right t (by unfold budget; omega))
      (fun _ hy => hy.mono (by unfold budget; omega)))

#print axioms first
end Cyclic.Orders.Coefficients.Shared
end
