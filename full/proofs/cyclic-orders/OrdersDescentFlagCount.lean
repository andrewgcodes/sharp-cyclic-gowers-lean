import OrdersDescentFlagDefs
import OrdersDescentFlagRound

/-! Given a visible defect, four unit intervals in each auxiliary
coordinate suffice. The same counting argument covers the difference
between an edge and its based representative. -/
noncomputable section
namespace Cyclic.Orders.Flag.Recover
open NearFour NearFour.Exact NearFour.Exact.Fast
open Nil (integral integral_zero)
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m d u q M n : ℕ} {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
    {Z : ZMod p → Vec m} {B W : ℝ} (P : Projection γ χ u q B W M)

structure IntegralState (x : Bundle m u q) : Prop where
  start : integral x.1
  middle : integral (x.2.1 - P.R x.1)
  last : integral (x.2.2 - P.dual x.2.1)

variable {P}

lemma difference {x : ZMod p} {A B : Bundle m u q} (ha : Fits P x A) (hb : Fits P x B) :
    IntegralState P (A-B) := by
  refine ⟨?_,?_,?_⟩
  · simpa only [Prod.fst_sub,sub_sub_sub_cancel_right] using ha.first.sub hb.first
  · simp only [Prod.fst_sub,Prod.snd_sub,map_sub]
    rw [sub_sub_sub_comm]
    exact ha.middle.sub hb.middle
  simp only [Prod.fst_sub,Prod.snd_sub,map_sub]
  rw [sub_sub_sub_comm]
  exact ha.last.sub hb.last

lemma IntegralState.pack {x : Bundle m u q} (h : IntegralState P x) :
    integral (Recover.pack P.R P.dual x) :=
  pack_int P.R P.dual h.start h.middle h.last

def colors (x : Bundle m u q) : (Fin u → ℤ) × (Fin q → ℤ) × (Fin q → ℤ) :=
  (fun i => ⌊aux x i⌋,fun i => ⌊x.2.1 i⌋,fun i => ⌊x.2.2 i⌋)

abbrev Bucket (a : ℕ) := Fin a → ℤ

def palette (a : ℕ) : Finset (Bucket a) := Fintype.piFinset (fun _ => Finset.Icc (-2) 1)

lemma palette_card (a : ℕ) : (palette a).card = 4^a := by
  rw [palette,Fintype.card_piFinset]
  simp [Int.card_Icc]

lemma palette_mem {a : ℕ} {x : Vec a} (h : ‖x‖ ≤ 3/2) :
    (fun i => ⌊x i⌋) ∈ palette a := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi := abs_le.mp ((Nil.abs_coord_le x i).trans h)
  exact Finset.mem_Icc.mpr ⟨Int.le_floor.mpr (by push_cast; linarith),
    Int.le_of_lt_add_one (Int.floor_lt.mpr (by push_cast; linarith))⟩

lemma integer_floor {a : ℕ} {x y : Vec a} (hi : integral (x-y))
    (h : (fun i => ⌊x i⌋) = fun i => ⌊y i⌋) : x = y := by
  funext i
  obtain ⟨z,hz⟩ := hi i
  rw [Pi.sub_apply] at hz
  have hx := Int.floor_le (x i)
  have hx' := Int.lt_floor_add_one (x i)
  have hh : ⌊x i⌋ = ⌊y i⌋ := congrFun h i
  rw [hh] at hx hx'
  have hu : (z:ℝ) < 1 := by linarith [Int.floor_le (y i)]
  have hl : (-1:ℝ) < z := by linarith [Int.lt_floor_add_one (y i)]
  have h₁ : z < 1 := by exact_mod_cast hu
  have h₂ : -1 < z := by exact_mod_cast hl
  exact sub_eq_zero.mp (by rw [hz,show z = 0 by omega,Int.cast_zero])

lemma determine {x y : Bundle m u q} (hx : IntegralState P x) (hy : IntegralState P y)
    (hv : vis x = vis y) (h : colors x = colors y) : x = y := by
  obtain ⟨ha,hb⟩ := Prod.mk.inj h
  obtain ⟨hb,hc⟩ := Prod.mk.inj hb
  have haux : aux x = aux y := integer_floor
    ((pair_symm_int (a:=m) (b:=u) hx.start).2.sub (pair_symm_int hy.start).2) ha
  have h₁ : x.1 = y.1 := (Fast.pair m u).symm.injective (Prod.ext hv haux)
  have h₂ : x.2.1 = y.2.1 := by
    apply integer_floor _ hb
    simpa only [h₁,sub_sub_sub_cancel_right] using hx.middle.sub hy.middle
  have h₃ : x.2.2 = y.2.2 := by
    apply integer_floor _ hc
    simpa only [h₂,sub_sub_sub_cancel_right] using hx.last.sub hy.last
  exact Prod.ext h₁ (Prod.ext h₂ h₃)

theorem count [NeZero p] {k : ℕ} (L : Bundle m u q → Vec k) {H : Type} [AddCommGroup H] [Fintype H] (g : H → Bundle m u q)
    (hg : ∀ x, IntegralState P (g x)) (hs : ∀ x, Short (g x) (3/2))
    (ht : ∀ x, vis (g x) ∈ Cube.values (defect Z))
    (hz : Lifts n Z) :
    (Cube.values (fun x => L (g x))).card ≤ 2^(n + 2*(u+q+q)) := by
  let _ : DecidableEq (Bundle m u q) := Classical.typeDecidableEq _
  let _ : DecidableEq (Vec k) := Classical.typeDecidableEq _
  have hsub : Cube.values (fun x => L (g x)) ⊆
      (Cube.values g).image L := by
    intro x hx
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨_,Cube.value_mem g v,rfl⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  let S := Cube.values (defect Z) ×ˢ (palette u ×ˢ (palette q ×ˢ palette q))
  refine le_trans (b:=S.card) ?_ ?_
  · apply Finset.card_le_card_of_injOn (fun X => (vis X,colors X))
    · intro x hx
      obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_product.mpr ⟨ht y,Finset.mem_product.mpr ⟨palette_mem (hs y).1,
        Finset.mem_product.mpr ⟨palette_mem (hs y).2.1,palette_mem (hs y).2.2⟩⟩⟩
    intro x hx y hy he
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hy
    exact determine (hg x) (hg y) (Prod.mk.inj he).1 (Prod.mk.inj he).2
  simp only [S,Finset.card_product,palette_card]
  rw [pow_add,pow_mul,show 2^2 = (4:ℕ) from rfl,pow_add,pow_add,mul_assoc (4^u)]
  exact Nat.mul_le_mul_right _ hz.regular

#print axioms count
end Cyclic.Orders.Flag.Recover
end
