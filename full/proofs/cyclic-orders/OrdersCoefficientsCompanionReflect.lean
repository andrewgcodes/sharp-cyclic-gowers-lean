import OrdersCoefficientsCompanionProject

/-! Return to the original constraints after finding the first
progression. Reflection at the marked bases ensures that the entire
new family is internal to that progression while the errors still
use the original d generators. -/
noncomputable section
namespace Cyclic.Orders.Companion.Height
open Finset Sharp Denom.Exact
open Coefficients (event)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {k n d L : ℕ}

lemma mark_exact (A : H → Prop) (q : H → V) (P : Fin d → V) (hn : 1 ≤ n)
    (h : eps n ≤ pr (event (k := k) A q (IBox L P))) :
    ∃ S : H → Prop, (∀ x, S x → A x) ∧ eps (2*n) ≤ pr S ∧
      ∀ {j : ℕ} (T : H → Prop), (∀ x, T x → S x) → eps j ≤ pr T →
        eps ((j+2*n)*2^k) ≤ pr (event (k := k) T q (IBox (L+k) P)) := by
  let B := Short.Individual.exactBalls V
  have he : eps n ≤ pr (event (k := k) A q (Coefficients.Thick B 0 (IBox L P))) :=
    h.trans (Cube.pr_mono (Coefficients.event_mono (fun _ h => h)
      (fun x hx => ⟨x,hx,by rw [sub_self]; exact B.zero _⟩)))
  obtain ⟨S,hs,hS,hT⟩ := Coefficients.mark A q B P hn he
  refine ⟨S,hs,hS,fun T ht hp => (hT T ht hp).trans ?_⟩
  apply Cube.pr_mono (Coefficients.event_mono (fun _ h => h) ?_)
  rintro x ⟨y,hy,hxy⟩
  rwa [show x = y from sub_eq_zero.mp hxy]

def rate (k : ℕ) := 4*2^k
def size (k L : ℕ) := rate k*L + (L+k)

lemma size_growth (k : ℕ) : Growth (size k) :=
  ((Growth.const (rate k)).mul Growth.base).add (Growth.base.add (Growth.const k))

theorem marked_model (k : ℕ) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ {n L d : ℕ}, 2 ≤ n → n ≤ L → d ≤ L →
      ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
        (A : H → Prop) (q : H → V) (P : Fin d → V), symbols A q ≤ 2^L →
        eps n ≤ pr (event (k := k) A q (IBox L P)) →
        ∃ (T : H → Prop) (r : ℕ) (U : Fin r → V), (∀ x, T x → A x) ∧
          r ≤ L^c ∧ (∀ x, T x → IBox (L^c) U (q x)) ∧
          eps (c*n) ≤ pr (event (k := k) T q (IBox (L^c) P)) := by
  obtain ⟨a,ha,hbox⟩ := Coefficients.box_height k
  obtain ⟨b,hb⟩ := (size_growth k).pow a
  let J := (a*rate k+2)*2^k
  let C := J+b+1
  refine ⟨C,by unfold C; omega,?_⟩
  intro n L d hn hl hd H V _ _ _ _ A q P hsy hE
  obtain ⟨S,hs,hpr,hmark⟩ := mark_exact A q P (by omega) hE
  have h₁ := hmark S (fun _ h => h) hpr
  rw [show (2*n+2*n)*2^k = rate k*n by unfold rate; ring] at h₁
  have hn' : 2 ≤ rate k*n :=
    hn.trans (Nat.le_mul_of_pos_left _ (by unfold rate; positivity))
  have hl' : rate k*n ≤ size k L := (Nat.mul_le_mul_left _ hl).trans (Nat.le_add_right _ _)
  have hu : L+k ≤ size k L := Nat.le_add_left _ _
  have hL : L ≤ size k L := (Nat.le_add_right _ _).trans hu
  have hs' := (Coefficients.symbols_mono (q := q) hs).trans
    (hsy.trans (Nat.pow_le_pow_right (by decide) hL))
  have h₂ : eps (rate k*n) ≤ pr (event (k := k) S q (IBox (size k L) P)) :=
    h₁.trans (Cube.pr_mono (Coefficients.event_mono (fun _ h => h)
      (fun _ h => h.mono hu)))
  obtain ⟨T,r,D,W,ht,hT,hr,_,_,_,hf⟩ := hbox hn' hl' (hd.trans hL) S q P hs' h₂
  have h₃ := hmark T ht hT
  rw [show (a*(rate k*n)+2*n)*2^k = J*n by unfold J; ring] at h₃
  have hw : (size k L)^a ≤ L^C :=
    (hb _ (hn.trans hl)).trans (Nat.pow_le_pow_right (by omega) (by unfold C; omega))
  have hsize : L+k ≤ L^C := hu.trans ((Nat.le_self_pow (by omega : a ≠ 0) _).trans hw)
  refine ⟨T,r,fun i => (D:ℚ)⁻¹ • W i,fun x hx => hs x (ht x hx),hr.trans hw,
    fun x hx => (hf x hx).mono hw,?_⟩
  exact (eps_le (Nat.mul_le_mul_right _ (by unfold C; omega : J ≤ C))).trans
    (h₃.trans (Cube.pr_mono (Coefficients.event_mono (fun _ h => h)
      (fun _ h => h.mono hsize))))

#print axioms mark_exact
#print axioms marked_model
end Cyclic.Orders.Companion.Height
end
