import OrdersRectNearFourShift

/-! The per-total matrix in the test is the *untagged* readout at
the representative of that total. It stays fixed when moving to any
of the replicas, even though the auxiliary base triple can have a
different total. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Three
open Drop (Trio total move)
open Denom.Exact Formal
open Cube (pr)
open Sharp (eps)
open scoped Classical
set_option autoImplicit false

variable {p r n l e d u v m a : ℕ} [Fact (Nat.Prime p)]
  {F : ZMod p → ZMod p → ℝ} {Y : ZMod p → Vec r}
  (P : Palette u F) (D : Private v F) (S : FirstTest n (2*l) e d F Y)

def target (ref : ZMod p → Trio (ZMod p)) (x : Trio (ZMod p))
    (i j k w : Formal (ZMod p)) :=
  pay F x i j k - w.eval (triple (raw D) (ref (total x)))

lemma test_one (hu : u ≤ n) (hv : v ≤ n) (hp : 2^(10*n+1) ≤ p) (hl : 1 ≤ l)
    (ha : l+11*n+3 ≤ a) (he : e+3 ≤ a) {c : Color u}
    {ref : ZMod p → Trio (ZMod p)}
    (hR : ∀ x, chosen P S c x → color P (ref (total x)) = color P x ∧
      total (ref (total x)) = total x)
    {x₀ x : Trio (ZMod p)} {s : ZMod p × ZMod p}
    (h₀ : chosen P S c x₀) (h₁ : chosen P S c (move x₀ s))
    (hx : chosen P S c (move x s)) (hk : key P s x = key P s x₀)
    {i j k w : Formal (ZMod p)}
    (vi : Live P D x.1 s.1 i ∧ Shared P S x₀ s i)
    (vj : Live P D x.2.1 s.2 j ∧ Shared P S x₀ s j)
    (vk : Live P D x.2.2 (-(s.1+s.2)) k ∧ Shared P S x₀ s k)
    (li : i.length ≤ 2^l) (lj : j.length ≤ 2^l) (lk : k.length ≤ 2^l) (lw : w.length ≤ 2^l)
    (ei : i.eval Y = w.eval Y) (ej : j.eval Y = w.eval Y) (ek : k.eval Y = w.eval Y) :
    ∃ z y, IBox a (sixCols D ref (move x s)) z ∧ IBox a S.U y ∧ target D ref x i j k w = z+y := by
  obtain ⟨hr,ht⟩ := hR _ hx
  have h₁' := six P D hu hv hp ref (move x s) hr ht vi.1.1 vj.1.1 vk.1.1 li lj lk lw
    (horizontal_eq S ei) (horizontal_eq S ej) (horizontal_eq S ek)
  have h₂' := compare P D S hl h₀.1 h₁.1 hk vi vj vk li lj lk
    (ej.trans ei.symm) (ek.trans ei.symm)
  refine ⟨_,_,h₁'.mono ha,h₂'.mono he,?_⟩
  rw [target,Drop.move_total]
  abel

def price (m : ℕ) := 16*m+16

lemma tag_le (m n : ℕ) : tagCost m n ≤ price m*n := by
  unfold tagCost price
  rw [add_mul,mul_assoc,mul_assoc,mul_comm n m]
  omega

lemma event_le (hu : u ≤ n) : (2*m+3)*(5*n)+(u+(u+u))*m ≤ price m*n := by
  have h := Nat.mul_le_mul_right m (by omega : u+(u+u) ≤ 3*n)
  unfold price
  rw [add_mul (2*m) 3,add_mul (16*m) 16,mul_assoc 2 m,mul_left_comm m 5,mul_assoc 16 m]
  rw [mul_assoc,mul_comm n m] at h
  omega

include P D S in
theorem build {out rank : ℕ} (hm : 0 < m) (hn : 1 ≤ n) (hu : u ≤ n) (hv : v ≤ n)
    (hp : 2^(10*n+1) ≤ p) (hl : 1 ≤ l) (ha : l+11*n+3 ≤ a) (he : e+3 ≤ a)
    (hcap : Family m a out (v+v+v+(v+v+v)) d rank) :
    Nonempty (TripleTest (price m*n) l out rank F Y) := by
  obtain ⟨c,hc⟩ := choose_color P S hu
  obtain ⟨ref,hR⟩ := references P S c
  obtain ⟨q,U,s,E,hq,hE,hshift⟩ := freeze_shifts hm hcap (by omega : 1 ≤ 5*n)
    (chosen P S c) hc (sixCols D ref) S.U
  obtain ⟨x₀,h₀,hpop⟩ := freeze_keys P hE s
  obtain ⟨hx₀,hshift₀,_⟩ := hshift _ h₀
  have hcol (j : Fin m) : color P x₀ = color P (move x₀ (s j)) :=
    hx₀.2.trans (hshift₀ j).2.symm
  choose V hV using fun t => box_pad (hq t) (U t)
  have tags (f : ZMod p × ZMod p → ZMod p) :
      ∃ tag : ZMod p → ZMod p → Labels (price m*n), ∀ a (w : Formal (ZMod p)),
        w.Valid (tag a) → ∀ i, Live P D a (f (s i)) w ∧ Shared P S x₀ (s i) w := by
    obtain ⟨tag,ht⟩ := make_tag P D S hu hv hcol f
    refine ⟨fun a x => Fin.castLE (Nat.pow_le_pow_right (by decide) (tag_le m n)) (tag a x),
      fun a w h => (ht _ w (h.mono ?_)).2⟩
    exact fun _ _ he => Fin.castLE_injective _ he
  obtain ⟨T₁,hT₁⟩ := tags Prod.fst
  obtain ⟨T₂,hT₂⟩ := tags Prod.snd
  obtain ⟨T₃,hT₃⟩ := tags (fun z => -(z.1+z.2))
  refine ⟨⟨_,(Drop.emono (event_le hu)).trans hpop,T₁,T₂,T₃,
    fun t => triple (raw D) (ref t),V,?_⟩⟩
  intro a₁ a₂ a₃ hx i j k w hi hj hk li lj lk lw ei ej ek
  obtain ⟨_,hQ,hgood⟩ := hshift _ hx.1
  refine hV _ _ _ (hgood _ ?_)
  intro y
  exact test_one P D S hu hv hp hl ha he hR hx₀ (hshift₀ y) (hQ y) (hx.2 y)
    (hT₁ _ _ hi y) (hT₂ _ _ hj y) (hT₃ _ _ hk y) li lj lk lw ei ej ek

#print axioms test_one
#print axioms build
end Cyclic.Orders.NearFour.Three
end
