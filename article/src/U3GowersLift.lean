import U3GowersEnergy

/-! Passing from modular to ordinary representatives. Counting sums rather
than differences leaves only two possible lifts for each sum. -/
noncomputable section
open Finset
open scoped Pointwise BigOperators ComplexConjugate
namespace Cyclic.U3.Analytic
open Counting
set_option autoImplicit false
open Cyclic.Gowers
variable {p n : ℕ} [NeZero p]

section
variable {G H : Type} [AddCommGroup G] [AddCommGroup H] [DecidableEq G] [DecidableEq H]

def pairs (A : Finset G) (a : G) := (A ×ˢ A).filter fun z => z.1 + z.2 = a

theorem count_pairs (S : Finset G) (π : G →+ H) (x : H) :
    (pairs (S.image π) x).card ≤
      ∑ y ∈ (S+S).filter (fun y => π y = x), (pairs S y).card := by
  let A := (S ×ˢ S).filter fun z => π (z.1 + z.2) = x
  let B := (S+S).filter fun y => π y = x
  have h : Set.MapsTo (fun z : G × G => z.1 + z.2) ↑A ↑B := by
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨add_mem_add (mem_product.mp hz).1 (mem_product.mp hz).2,he⟩
  apply le_trans _ (le_of_eq (b := ∑ y ∈ B, (pairs S y).card) (a := A.card) ?_)
  · refine card_le_card_of_surjOn (Prod.map (⇑π) (⇑π)) ?_
    rintro ⟨u,v⟩ huv
    obtain ⟨huv,he⟩ := mem_filter.mp huv
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
    exact ⟨(a,b),mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩, (map_add π a b).trans he⟩,rfl⟩
  · rw [card_eq_sum_card_fiberwise h]
    refine sum_congr rfl fun y hy => ?_
    apply congrArg Finset.card
    ext z
    have he := (mem_filter.mp hy).2
    simp only [A,pairs,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(congrArg π h.2).trans he⟩,h.2⟩⟩

theorem energy_image (S : Finset G) (π : G →+ H)
    (hπ : ∀ x, ((S+S).filter (fun y => π y = x)).card ≤ 2) :
    (S.image π).addEnergy (S.image π) ≤ 2 * S.addEnergy S := by
  rw [addEnergy_eq_sum_sq',addEnergy_eq_sum_sq']
  have h (y) (hy : y ∈ S+S) : π y ∈ S.image π + S.image π := by
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hy
    rw [map_add]
    exact add_mem_add (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
  change (∑ x ∈ S.image π + S.image π, (pairs (S.image π) x).card^2) ≤
    2 * ∑ y ∈ S+S, (pairs S y).card^2
  rw [← sum_fiberwise_of_maps_to h, mul_sum]
  refine sum_le_sum fun x _ => ?_
  let V := (S+S).filter (fun y => π y = x)
  apply le_trans (Nat.pow_le_pow_left (count_pairs S π x) 2)
  have hc := sum_mul_sq_le_sq_mul_sq V (fun _ => (1:ℕ)) (fun y => (pairs S y).card)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
  exact hc.trans (Nat.mul_le_mul_right _ (hπ x))
end

def vertical (ξ : ZMod p → ZMod p) (x : ZMod p) := ((ξ x).val:ℤ)

def reduce (p : ℕ) : ZMod p × ℤ →+ ZMod p × ZMod p where
  toFun z := (z.1, ↑z.2)
  map_zero' := by simp
  map_add' x y := by simp

theorem reduce_image (A : Finset (ZMod p)) (ξ : ZMod p → ZMod p) :
    (Cube.points (vertical ξ) A).image (reduce p) = Cube.points ξ A := by
  ext ⟨x,y⟩
  simp [Cube.points, reduce, vertical]

theorem two_reps (A : Finset (ZMod p)) (ξ : ZMod p → ZMod p) (x : ZMod p × ZMod p) :
    ((Cube.points (vertical ξ) A + Cube.points (vertical ξ) A).filter
      (fun y => reduce p y = x)).card ≤ 2 := by
  let B : Finset (ZMod p × ℤ) := {(x.1, ↑x.2.val), (x.1, ↑x.2.val + (p:ℤ))}
  apply le_trans _ (show B.card ≤ 2 by
    apply le_trans (card_insert_le _ _); simp)
  apply card_le_card
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hy
  simp only [Cube.points,mem_image] at ha hb
  obtain ⟨a,_,rfl⟩ := ha
  obtain ⟨b,_,rfl⟩ := hb
  have h1 : a+b = x.1 := congrArg Prod.fst he
  have h2 : ξ a + ξ b = x.2 := by
    simpa [reduce,vertical] using congrArg Prod.snd he
  have hu := (ξ a).val_lt
  have hv := (ξ b).val_lt
  simp only [B,mem_insert,mem_singleton,Prod.mk_add_mk,Prod.mk.injEq, h1, ← h2, ZMod.val_add,
    vertical]
  by_cases hl : (ξ a).val + (ξ b).val < p
  · rw [Nat.mod_eq_of_lt hl]; exact Or.inl ⟨trivial, by omega⟩
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]; exact Or.inr ⟨trivial, by omega⟩

theorem energy_vertical (A : Finset (ZMod p)) (ξ : ZMod p → ZMod p) :
    ((Cube.points ξ A).addEnergy (Cube.points ξ A) : ℝ) ≤
      2 * ((Cube.points (vertical ξ) A).addEnergy (Cube.points (vertical ξ) A) : ℝ) := by
  have h := energy_image (Cube.points (vertical ξ) A) (reduce p) (two_reps A ξ)
  rw [reduce_image] at h
  exact_mod_cast h

#print axioms energy_vertical
end Cyclic.U3.Analytic
