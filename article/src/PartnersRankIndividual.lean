import PartnersRankPopular
import DenomExactGrowth

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Rank
open Counting Cube Denom.Exact
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
  {n L a b c d e k r m : ℕ} {K : ℝ}


def input (c n : ℕ) := c*n + (n^c+1) + 6
def raised (n : ℕ) := n + (n^5+n)
def price (a c : ℕ) := a+(c+(a+a))*3

lemma height {d m h : ℕ} (hm : 2 ≤ m) (hd : d ≤ m) (hh : h+3 ≤ m) :
    d * (Short.bound d (6*2^h) * 2^h) ≤ 2^(raised m) := by
  have h₁ : d ≤ 2^m := hd.trans Nat.lt_two_pow_self.le
  have h₂ : 6*2^h ≤ 2^m := by
    have h₃ := Nat.pow_le_pow_right (by decide : 0 < 2) hh
    rw [pow_add,mul_comm] at h₃
    exact (Nat.mul_le_mul_right _ (by decide : 6 ≤ 2^3)).trans h₃
  rw [raised,pow_add,pow_add]
  exact Nat.mul_le_mul h₁ (Nat.mul_le_mul (Short.bound_le hm hd h₂)
    (Nat.pow_le_pow_right (by decide) (by omega)))

lemma choose_cost (a c : ℕ) : ∃ e : ℕ, c ≤ e ∧ c+(a+a) ≤ e ∧ price a c ≤ e ∧
    ∀ n : ℕ, 2 ≤ n → raised (input c n) ≤ n^e := by
  have h : Growth (input c) :=
    (((Growth.const c).mul Growth.base).add ((Growth.base.pow c).add
      (Growth.const 1))).add (Growth.const 6)
  obtain ⟨r,hr⟩ := h.add ((h.pow 5).add h)
  refine ⟨c+(a+a)+price a c+r,by omega,by omega,by omega,?_⟩
  exact fun n hn => (hr _ hn).trans (Nat.pow_le_pow_right (by omega) (by omega))

lemma joint {f t : H → V} (hk : 2 ≤ K)
    (hf : len (defects f) ≤ K^a) (ht : len (values t) ≤ K^(c+(a+a))) :
    len (defects (f-t)) ≤ K^(price a c) := by
  have hk' := zero_le_two.trans hk
  rw [price,pow_add,pow_mul]
  exact (def_len_sub _ _).trans (mul_le_mul hf
    ((Short.Individual.defect_size_of_values _).trans (pow_le_pow_left₀ (len_nonneg _) ht 3))
      (len_nonneg _) (by positivity))

theorem individual (hm : Mixed) : Individual := by
  intro a
  obtain ⟨c,hc⟩ := mixed_at hm a
  obtain ⟨e,he,h₁,h₂,h₃⟩ := choose_cost a c
  refine ⟨e,?_⟩
  intro H V _ _ _ _ n L K hn hl hln hk hkl f hd hf
  obtain ⟨S,r,U,hs,hS,hr,hu⟩ := popular hc hn hl hln hk hkl hd hf
  obtain ⟨z,t,hz,ht,hf'⟩ := extend hk hd hs hS hu
  obtain ⟨P,w,hw,hjoint,hp⟩ :=
    Short.Individual.refine_coordinates (f-t) U z hz
      (fun x => sub_eq_iff_eq_add.mpr (hf' x))
  have hri : r ≤ input c n := (hr.trans (Nat.mul_le_mul_left c hln)).trans
    (by unfold input; omega)
  have hsize := height (by unfold input; omega : 2 ≤ input c n) hri
    (show n^c+1+3 ≤ input c n by unfold input; omega)
  obtain ⟨Q,b,hb,hb',heq⟩ := Short.Individual.pad (hr.trans (Nat.mul_le_mul_right L he)) P w hw
  have hk' := one_le_two.trans hk
  refine ⟨Q,b,t,fun x i => (hb x i).trans
    (hsize.trans (Nat.pow_le_pow_right (by decide) (h₃ _ hn))),
    ht.trans (pow_le_pow_right₀ hk' h₁),
    hb'.trans (hjoint.trans ((joint hk hd ht).trans (pow_le_pow_right₀ hk' h₂))),?_⟩
  intro x
  exact sub_eq_iff_eq_add.mp ((hp x).trans (heq x))

#print axioms choose_cost
#print axioms individual

end Cyclic.Partners.Rank
end
