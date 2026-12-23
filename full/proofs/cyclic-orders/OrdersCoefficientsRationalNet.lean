import OrdersCoefficientsClear
import NetworkCommon
import OrdersNetworkUses

/-! Uniform good pairs for arbitrary rational coefficient inputs. The
exceptional set is fixed before choosing any of the coefficient rows. -/
noncomputable section
namespace Cyclic.Orders.Coefficients.Net
open Finset Denom.Exact Short Counting
open scoped Classical BigOperators
set_option autoImplicit false
variable {H V : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup H] [Fintype H]
variable {t s d j k L K u : ℕ} {B : Balls V} {A : Finset V}

def input (L : ℕ) := 3*(L+L+1)
def height (L : ℕ) := ((input L)^5+1)^17
def bound (L : ℕ) := input L + (height L)^42

lemma input_le (L : ℕ) : L+L ≤ input L := by unfold input; omega

lemma height_le (L : ℕ) : input L ≤ height L := by
  unfold height
  exact (Nat.le_self_pow (by decide : 5 ≠ 0) _).trans
    ((Nat.le_succ _).trans (Nat.le_self_pow (by decide) _))

lemma bound_le (L : ℕ) : L ≤ bound L :=
  ((Nat.le_add_right _ _).trans (input_le L)).trans (Nat.le_add_right _ _)

lemma growth : Growth bound := by
  have h := Growth.base
  have g : Growth input := (Growth.const 3).mul ((h.add h).add (Growth.const 1))
  exact g.add ((((g.pow 5).add (Growth.const 1)).pow 17).pow 42)

lemma comb (hL : 2 ≤ L) (hd : d ≤ L) {P : Fin d → V} (hP : ∀ i, Uses L A (P i))
    (c : Fin d → ℤ) (hc : Network.Small (2^L) c) :
    Uses (L^5) A (ev P c) := by
  have hh := Uses.combo hL hd (Short.smallVec_rat (by positivity) hc) hP
  simpa only [rat,Int.cast_smul_eq_zsmul,ev] using hh

lemma list_sources {P : Fin j → V} {M : (Fin d → ℚ) →ₗ[ℚ] V}
    (hP : ∀ i, Uses L A (P i)) (hM : Columns L A M) : ∀ i, Uses L A (lists P M i) := by
  intro i
  unfold lists
  cases i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact hM _
  | right i => rw [Fin.append_right]; exact hP _

theorem global (hB : Lift.Stable B) (hL : 2 ≤ L) (hd : d ≤ L) (hj : j ≤ L)
    (hA : A.card ≤ 2^L) {P : Fin j → V} (hP : ∀ i, Uses L A (P i))
    {M : H → (Fin d → ℚ) →ₗ[ℚ] V} (hM : ∀ x, Columns L A (M x)) (t : ℕ) :
    ∃ (k : ℕ) (W : Fin k → V) (E : H × H → Prop),
      k ≤ bound L ∧ (∀ i, Uses L A (W i)) ∧ num E ≤ size H ^ 2 / 20 ∧
        ∀ x y, ¬E (x,y) → Good B t L P (bound L*t) (bound L) W (M x) (M y) (M (x+y)) := by
  let U x := lists P (M x)
  let R := fun x y a b c => Network.Small (2^(input L)) a ∧ Network.Small (2^(input L)) b ∧
    Network.Small (2^(input L)) c ∧
    B.near t (ev (U x) a + ev (U y) b + ev (U (x+y)) c)
  have hs : L ≤ input L := (Nat.le_add_right _ _).trans (input_le L)
  have hr : d+j ≤ input L := (Nat.add_le_add hd hj).trans (input_le L)
  have hh := height_le L
  have h5 := hs.trans (Nat.le_self_pow (by decide : 5 ≠ 0) _)
  obtain ⟨D,hD,ha⟩ := Uses.alphabet (hL.trans h5)
    (hA.trans (Nat.pow_le_pow_right (by decide) h5))
  have hm (x : H) (a) (hc : Network.Small (2^(input L)) a) : ev (U x) a ∈ D :=
    ha _ (comb (hL.trans hs) hr (fun i => (list_sources hP (hM x) i).mono hs) a hc)
  have hb (a) (hc : Network.Small (d := d+j) (2^(input L)) a) :
      Network.Small (2^(height L)) a :=
    fun i => (hc i).trans (Nat.pow_le_pow_right (by decide) hh)
  have hv : Valid B t (2^(height L)) U D R := by
    rintro x y a b c ⟨haa,hbb,hcc,he⟩
    exact ⟨hb _ haa,hb _ hbb,hb _ hcc,hm _ _ haa,hm _ _ hbb,hm _ _ hcc,he⟩
  obtain ⟨k,W,E,hk,hW,hE,hg⟩ := network (hL.trans (hs.trans hh)) (hr.trans hh) hD hv hB
  have hw : (height L)^42 ≤ bound L := Nat.le_add_left _ _
  refine ⟨k,W,E,hk.trans hw,?_,hE,?_⟩
  · intro i
    obtain ⟨x,j,he⟩ := hW i
    rw [he]
    exact list_sources hP (hM x) j
  intro x y he
  apply good_of_int (K := (height L)^42) hB
  intro a b c ha hb hc hnear
  exact (hg x y he a b c ⟨ha,hb,hc,hnear⟩).1.mono (Nat.mul_le_mul_right t hw) (fun _ h => h)

#print axioms global
end Cyclic.Orders.Coefficients.Net
end
