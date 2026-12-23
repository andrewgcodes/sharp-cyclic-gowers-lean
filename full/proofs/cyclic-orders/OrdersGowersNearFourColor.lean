import OrdersNearFourDefs
import U3GowersGraph

/-! Separate a finite list of integer errors by one auxiliary character.
The prime used in this proof is unrelated to the original period. Only
the length of the error list enters the final number of colors. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Spectrum
open Finset
open scoped Classical
set_option autoImplicit false
variable {b r p : ℕ}

private theorem multiplier (V : Finset ℤ) [Fact (Nat.Prime p)]
    (hV : ∀ d ∈ V, d.natAbs < p) (hc : V.card * (4*r+1) < p) :
    ∃ q : ZMod p, ∀ d ∈ V, ∀ i : ℤ, -2*(r:ℤ) ≤ i → i ≤ 2*(r:ℤ) →
      q * (d:ZMod p) = i → d = 0 := by
  let I := Icc (-2*(r:ℤ)) (2*(r:ℤ))
  let bad : Finset (ZMod p) :=
    (V ×ˢ I).image (fun z => (z.2:ZMod p)/(z.1:ZMod p))
  have hI : I.card = 4*r+1 := by rw [show I = _ from rfl,Int.card_Icc]; omega
  have hb : bad.card < (univ : Finset (ZMod p)).card := by
    rw [card_univ,ZMod.card]
    exact card_image_le.trans_lt (by rw [card_product,hI]; exact hc)
  obtain ⟨q,_,hq⟩ := exists_mem_notMem_of_card_lt_card hb
  refine ⟨q,?_⟩
  intro d hd i hi hi' h
  by_contra hne
  have hd' : (d:ZMod p) ≠ 0 := by
    intro he
    have ht := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp he)
    rw [Int.natAbs_natCast] at ht
    exact (hV d hd).not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hne) ht)
  apply hq
  exact mem_image.mpr ⟨(d,i),mem_product.mpr ⟨hd,mem_Icc.mpr ⟨hi,hi'⟩⟩,
    ((eq_div_iff hd').mpr h).symm⟩

private lemma short_sum {x y z w : ℕ} (hr : 0 < r)
    (h₁ : x/r = z/r) (h₂ : y/r = w/r) :
    -2*(r:ℤ) ≤ (x:ℤ) + y - (z+w) ∧ (x:ℤ) + y - (z+w) ≤ 2*(r:ℤ) := by
  have hx := Nat.mod_add_div x r
  have hy := Nat.mod_add_div y r
  rw [h₁] at hx
  rw [h₂] at hy
  have := Nat.mod_add_div z r
  have := Nat.mod_add_div w r
  have := Nat.mod_lt x hr
  have := Nat.mod_lt y hr
  have := Nat.mod_lt z hr
  have := Nat.mod_lt w hr
  omega

theorem color (V : Finset ℤ) (hV : V.card ≤ 2^b) :
    ∃ f : ℤ → Fin (2^(b+4)), ∀ x y z w : ℤ,
      x+y-(z+w) ∈ V → f x = f z → f y = f w → x+y=z+w := by
  let D := 8 * 2^b
  have hpD : 0 < D := by unfold D; positivity
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (max D (1+∑ d ∈ V, d.natAbs))
  let _ : Fact (Nat.Prime p) := ⟨hpr⟩
  obtain ⟨hD,hs⟩ := max_le_iff.mp hp
  let r := p / D
  have hr : 0 < r := Nat.div_pos hD hpD
  have hu : p < 2^(b+4)*r := by
    have he : 2^(b+4) = D*2 := by unfold D; rw [pow_add]; ring
    rw [he,mul_assoc]
    exact (Nat.lt_mul_div_succ p hpD).trans_le (Nat.mul_le_mul_left _ (by change r+1 ≤ _; omega))
  have hc : V.card * (4*r+1) < p := by
    apply lt_of_lt_of_le _ (Nat.mul_div_le p D)
    change _ < 8*2^b*r
    refine (Nat.mul_le_mul_right _ hV).trans_lt ?_
    rw [mul_comm 8, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have hd (d : ℤ) (h : d ∈ V) : d.natAbs < p := by
    have : d.natAbs ≤ ∑ z ∈ V, z.natAbs := single_le_sum (fun _ _ => Nat.zero_le _) h
    omega
  obtain ⟨q,hq⟩ := multiplier V hd hc
  let f (x : ℤ) : Fin (2^(b+4)) :=
    ⟨(q*(x:ZMod p)).val / r, (Nat.div_lt_iff_lt_mul hr).mpr ((ZMod.val_lt _).trans hu)⟩
  refine ⟨f,?_⟩
  intro x y z w hv h₁ h₂
  have h := short_sum (x := (q*(x:ZMod p)).val) (y := (q*(y:ZMod p)).val)
    (z := (q*(z:ZMod p)).val) (w := (q*(w:ZMod p)).val) hr
    (congrArg Fin.val h₁) (congrArg Fin.val h₂)
  apply sub_eq_zero.mp
  exact hq _ hv _ h.1 h.2 (by simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,
    ZMod.natCast_zmod_val,mul_sub,mul_add])

#print axioms color
end Cyclic.Orders.NearFour.Spectrum
end
