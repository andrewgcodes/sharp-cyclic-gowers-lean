import SharpPartnersRareDefs
import GowersOrthogonality

noncomputable section
namespace Cyclic.Sharp.Balance
open Coord Vertical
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

lemma pairing_multiple (k : Z d) (q : ℕ) (x : Vec d) :
    pairing (fun i => (q:ℤ) * k i) x = (q:ℝ) * pairing k x := by
  simp [pairing, Finset.mul_sum, mul_assoc]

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

/-- Distinct points of a progression hitting integers cannot be closer
than N if the first N positive multiples of its slope are nonintegral. -/
lemma gap {c b : ℝ} {N : ℕ}
    (h : ∀ q < N, ¬∃ z : ℤ, ((q+1:ℕ) : ℝ) * b = z)
    {x y : ℕ} (hx : ∃ z : ℤ, c + (x:ℝ)*b = z) (hy : ∃ z : ℤ, c + (y:ℝ)*b = z)
    (hlt : x < y) : x+N < y := by
  by_contra! hle
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  apply h (y-x-1) (by omega)
  refine ⟨v-u,?_⟩
  rw [show y-x-1+1 = y-x by omega, Nat.cast_sub hlt.le,Int.cast_sub]
  linarith

/-- Pack the disjoint intervals of length N starting at the hits into
an interval of length p+N. No divisibility condition on p is used. -/
lemma packing [NeZero p] {N : ℕ} (hN : N ≤ p) {c b : ℝ}
    (h : ∀ q < N, ¬∃ z : ℤ, ((q+1:ℕ) : ℝ) * b = z) :
    Cube.pr (fun x : ZMod p => ∃ z : ℤ, c + (x.val:ℝ)*b = z) * N ≤ 2 := by
  let E := fun x : ZMod p => ∃ z : ℤ, c + (x.val:ℝ)*b = z
  let S := Finset.univ.filter E
  let f : S × Fin N → Fin (p+N) := fun x =>
    ⟨x.1.val.val + x.2.val, Nat.add_lt_add (ZMod.val_lt _) x.2.isLt⟩
  have hinj : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    have he' : x.val.val + i.val = y.val.val + j.val := congrArg Fin.val he
    have hx : E x.val := (Finset.mem_filter.mp x.property).2
    have hy : E y.val := (Finset.mem_filter.mp y.property).2
    have hxy : x.val.val = y.val.val := by
      rcases lt_trichotomy x.val.val y.val.val with hl | hl | hl
      · have := gap h hx hy hl
        omega
      · exact hl
      · have := gap h hy hx hl
        omega
    exact Prod.ext (Subtype.ext (ZMod.val_injective p hxy)) (Fin.ext (by dsimp; omega))
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe] at hc
  have ht : (S.card:ℝ) * N ≤ 2 * (p:ℝ) := by
    exact_mod_cast (show S.card * N ≤ 2 * p by omega)
  rw [Cube.pr_num,div_mul_eq_mul_div,div_le_iff₀ (size_pos _),size,ZMod.card]
  exact ht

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

#print axioms packing
#print axioms affine
end Rarity

end Cyclic.Sharp.Balance
end
