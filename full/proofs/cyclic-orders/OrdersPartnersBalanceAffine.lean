import OrdersBalanceDefs
import SharpPartnersRareAffine

noncomputable section
namespace Cyclic.Orders.Nil.Balance
open Sharp.Vertical
open Sharp (Z)
open scoped Classical BigOperators
set_option autoImplicit false

variable {d e p : ℕ} {G : Model d} {H : Model e}

open Counting

/-- The exceptional shifts come from finitely many obstructions on the
original model, independent of both the period and the curve. -/
def Rare (G : Model d) (f : ∀ {p : ℕ}, Cycle G p → ℤ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (T : Finset (Test G)) (N : ℕ),
    ∀ (p : ℕ) [NeZero p], N ≤ p → ∀ g : Cycle G p, Avoid T g.path →
    Cube.pr (fun h : ZMod p => ∃ z : ℤ, f g h.val = z) ≤ ε

namespace Rarity

open Sharp.Balance.Rarity (packing pairing_multiple)

def multiple (L : Test G) (q : ℕ) : Test G where
  k := L.k
  pos := L.pos
  le := L.le
  l i := (↑(q+1 : ℕ) : ℤ) * L.l i
  ne := by
    intro he
    apply L.ne
    ext i
    exact (mul_eq_zero.mp (congrFun he i)).resolve_left (by positivity)
  support i hi := by rw [L.support i hi, mul_zero]
  kills i j hij := by rw [pairing_multiple,L.kills i j hij,mul_zero]

lemma multiple_value (L : Test G) (q : ℕ) (g : ℤ → Vec d) :
    (multiple L q).value g = ((q+1:ℕ) : ℝ) * L.value g :=
  pairing_multiple L.l (q+1) (lead L.k g)

lemma avoid_multiple {N : ℕ} {g : Cycle G p} {L : Test G}
    (ha : Avoid ((Finset.range N).image (multiple L)) g.path) :
    ∀ q < N, ¬∃ z : ℤ, ((q+1:ℕ) : ℝ) * L.value g.path = z := by
  intro q hq
  have hh := ha (multiple L q) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr hq))
  simpa only [Test.hit,multiple_value] using hh

lemma affine {f : ∀ {p : ℕ}, Cycle G p → ℤ → ℝ} (L : Test G)
    (he : ∀ {p : ℕ} (g : Cycle G p), ∃ c : ℝ, ∀ h : ℤ,
      f g h = c + (h:ℝ) * L.value g.path) : Rare G f := by
  intro ε hε
  obtain ⟨N,hN⟩ := exists_nat_gt (2/ε)
  have hpos : 0 < (N:ℝ) := lt_trans (by positivity) hN
  rw [div_lt_iff₀ hε,mul_comm] at hN
  refine ⟨(Finset.range N).image (multiple L),N,?_⟩
  intro p _ hp g ha
  obtain ⟨c,hc⟩ := he g
  simp only [hc,Int.cast_natCast]
  apply le_of_mul_le_mul_right _ hpos
  exact (packing hp (c := c) (avoid_multiple (g := g) ha)).trans hN.le

lemma constant {f : ∀ {p : ℕ}, Cycle G p → ℤ → ℝ} (L : Test G)
    (he : ∀ {p : ℕ} (g : Cycle G p) (h : ℤ), f g h = L.value g.path) : Rare G f := by
  intro ε hε
  refine ⟨{L},0,?_⟩
  intro p _ _ g ha
  have hh : ¬∃ z : ℤ, L.value g.path = z := ha L (Finset.mem_singleton_self _)
  simp only [he,hh,Gowers.pr_expect,if_false,
    Fintype.expect_const]
  exact hε.le

end Rarity

variable {ι : ∀ {p : ℕ}, Cycle G p → ℤ → Cycle H p}

open Counting

lemma Rarity.union
    (hr : ∀ L : Test H, Rare G (fun g h => L.value (ι g h).path))
    (S : Finset (Test H)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T : Finset (Test G)) (N : ℕ), ∀ (p : ℕ) [NeZero p], N ≤ p →
    ∀ g : Cycle G p, Avoid T g.path →
      (𝔼 h : ZMod p, if Avoid S (ι g (h.val:ℤ)).path then (0:ℝ) else 1) ≤ ε := by
  let δ := ε / (S.card + (1:ℝ))
  have hδ : 0 < δ := by unfold δ; positivity
  have hsum : size S * δ ≤ ε := by
    rw [size,Fintype.card_coe]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  choose T N h using fun L : S => hr L.val δ hδ
  refine ⟨Finset.univ.biUnion T,Finset.univ.sup N,?_⟩
  intro p _ hp g ha
  have he (L : S) : Cube.pr (fun x : ZMod p => L.val.hit (ι g x.val).path) ≤ δ := by
    have hn := (Finset.le_sup (f := N) (Finset.mem_univ L)).trans hp
    refine h L p hn g (fun K hK => ha K ?_)
    exact Finset.mem_biUnion.mpr ⟨L,Finset.mem_univ _,hK⟩
  have hu := (Cube.pr_union_bound he).trans hsum
  rw [Gowers.pr_expect] at hu
  apply le_trans _ hu
  apply Finset.expect_le_expect
  intro x _
  by_cases hx : Avoid S (ι g (x.val:ℤ)).path
  · rw [if_pos hx]
    split <;> norm_num
  · rw [if_neg hx]
    unfold Avoid at hx
    push Not at hx
    obtain ⟨L,hL,ht⟩ := hx
    rw [if_pos ⟨⟨L,hL⟩,ht⟩]

#print axioms Rarity.union

#print axioms Rarity.affine
end Cyclic.Orders.Nil.Balance
end
