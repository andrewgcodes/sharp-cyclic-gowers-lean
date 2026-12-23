import OrdersLowerNearFourPullBase

/-! Inflation of the dyadic index absorbs the finite theorem's initial
cutoff. The logarithmic size of the dual grid and the diameter of
every allowed word are bounded simultaneously. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Pull
open Finset
open Sharp (Z Grid)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
variable {M d n A C : ℕ}

def modulus (C A n : ℕ) := 2^((C+A+4)*n)

theorem modulus_pos (C A n : ℕ) : 0 < modulus C A n := by unfold modulus; positivity

theorem volume [NeZero (modulus C A n)] (hc : C+A+4 ≤ n) (hd : d ≤ n) :
    Real.log (Fintype.card (Dual (modulus C A n) d)) ≤ (n:ℝ)^3 := by
  have he : Fintype.card (Dual (modulus C A n) d) = 2^(((C+A+4)*n)*d) := by
    change Fintype.card (AddChar (Fin d → ZMod (modulus C A n)) ℂ) = _
    rw [AddChar.card_eq,Fintype.card_fun,Fintype.card_fin,ZMod.card,
      modulus,← pow_mul]
  rw [he,Nat.cast_pow,Real.log_pow]
  refine (mul_le_of_le_one_right (by positivity)
    (show Real.log (2:ℝ) ≤ 1 by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])).trans ?_
  have hh : (C+A+4)*n*d ≤ n^3 := by
    rw [show n^3 = n*n*n by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right n hc) hd
  exact_mod_cast hh

theorem no_wrap {s : ℕ} (hn : 2 ≤ n) (hs : s ≤ n) :
    (2^s+2^s)+2^(C*n)*(2^s+2^s) < modulus C A n := by
  have h : 1 + 2^(C*n) ≤ 2^(C*n+1) := by
    rw [pow_succ]
    have : 1 ≤ (2:ℕ)^(C*n) := Nat.one_le_pow _ _ (by decide)
    omega
  rw [← one_add_mul,← Nat.mul_two,← pow_succ]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right _ h)
  rw [← pow_add,modulus,add_mul,add_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

variable {G H X : Type} [AddCommGroup G] [AddCommGroup H] [DecidableEq H]

lemma sumset_card [DecidableEq G] (f : G →+ H) (S : Finset G) :
    (S.image f + S.image f).card ≤ (S+S).card := by
  refine (card_le_card (t := (S+S).image f) ?_).trans card_image_le
  intro z hz
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨a+b,add_mem_add ha hb,map_add f _ _⟩

omit [AddCommGroup G] [AddCommGroup H] in
lemma partition_card (f : G → H) (S : Finset G) (r : H → G)
    (hr : ∀ x ∈ S, r (f x) = x) (u : G → X) :
    ((S.image f).image (u ∘ r)).card ≤ (S.image u).card := by
  apply card_le_card
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [Function.comp_apply,hr _ hy]
  exact mem_image_of_mem u hy

omit [AddCommGroup G] [AddCommGroup H] in
lemma preimage_card (f : G → H) {S : Finset G} {T : Finset H} (h : T ⊆ S.image f) :
    T.card ≤ (S.filter fun x => f x ∈ T).card := by
  apply card_le_card_of_surjOn f
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp (h hy)
  exact ⟨x,mem_filter.mpr ⟨hx,hy⟩,rfl⟩

#print axioms volume
#print axioms no_wrap
end Cyclic.Orders.NearFour.Pull
end
