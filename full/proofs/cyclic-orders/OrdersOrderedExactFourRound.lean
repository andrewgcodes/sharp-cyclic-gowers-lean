import OrdersOrderedExactFourDefs
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {p n t r d A C : ℕ}

namespace SlopeProof
variable {χ : Fin r → ZMod p} {B : Set (Slope χ)} {k h J : ℕ}

def freq (χ : Fin r → ZMod p) : (Fin r → ℤ) →+ ZMod p where
  toFun z := ∑ i, (z i:ZMod p)*χ i
  map_zero' := by simp
  map_add' v w := by simp [add_mul,sum_add_distrib]

def realVec (r : ℕ) : (Fin r → ℤ) →+ Vec r where
  toFun z i := (z i:ℝ)
  map_zero' := by ext;simp
  map_add' v w := by ext;simp

theorem cell_add {R S : ℝ} {u v : Slope χ} (hu : u ∈ slopeCell χ R)
    (hv : v ∈ slopeCell χ S) : u+v ∈ slopeCell χ (R+S) := by
  obtain ⟨a,rfl,ha⟩ := hu
  obtain ⟨b,rfl,hb⟩ := hv
  exact ⟨a+b,map_add _ _ _,fun i => (abs_add_le _ _).trans (add_le_add (ha i) (hb i))⟩

theorem cell_sums (χ : Fin r → ZMod p) (k : ℕ) (R : ℝ) :
    sums k (slopeCell χ R) ⊆ slopeCell χ (k*R) := by
  induction k with
  | zero =>
    simp only [sums,Nat.cast_zero,zero_mul]
    intro x hx
    rw [Set.mem_zero.mp hx]
    exact ⟨0,map_zero _,by simp⟩
  | succ k ih =>
    intro x hx
    rw [sums,succ_nsmul] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp hx
    rw [Nat.cast_succ,add_mul,one_mul]
    exact cell_add (ih hu) hv

variable [NeZero p]

def rounded (χ : Fin r → ZMod p) (B : Set (Slope χ)) : Finset (ZMod p) :=
  univ.filter fun x => ∃ (z : Fin r → ℤ) (v : Vec r), freq χ z = x ∧
    slopeMk χ v ∈ B ∧ ∀ i, |v i - (z i:ℝ)| ≤ 1

theorem rounded_zero (hB : 0 ∈ B) : 0 ∈ rounded χ B :=
  mem_filter.mpr ⟨mem_univ _,0,0,map_zero _,by rwa [map_zero],by simp⟩

theorem rounded_sum {x : ZMod p} (hx : x ∈ k • rounded χ B) :
    ∃ z, freq χ z = x ∧ ∃ b ∈ sums k B,
      slopeMk χ (realVec r z) - b ∈ slopeCell χ k := by
  induction k generalizing x with
  | zero =>
    rw [zero_smul,mem_zero] at hx
    subst x
    exact ⟨0,map_zero _,0,by simp [sums],0,by simp,by simp⟩
  | succ k ih =>
    rw [succ_nsmul] at hx
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hx
    obtain ⟨z,rfl,b,hb,he⟩ := ih hu
    obtain ⟨w,y,rfl,hy,hw⟩ := (mem_filter.mp hv).2
    refine ⟨z+w,map_add _ _ _,b+slopeMk χ y,?_,?_⟩
    · rw [sums,succ_nsmul];exact Set.add_mem_add hb hy
    · rw [map_add,map_add,add_sub_add_comm,Nat.cast_succ]
      apply cell_add he
      refine ⟨realVec r w - y,map_sub _ _ _,fun i => ?_⟩
      rw [Pi.sub_apply,abs_sub_comm]
      exact hw i

def floorVec (v : Vec r) : Fin r → ℤ := fun i => ⌊v i⌋

theorem floor_close (v : Vec r) (i : Fin r) : |v i - (floorVec v i : ℝ)| ≤ 1 :=
  (abs_le.mpr (by unfold floorVec;constructor <;>
    linarith [Int.floor_le (v i),Int.lt_floor_add_one (v i)]))

omit [NeZero p] in
theorem cell_offset {u : Vec r} {z : Fin r → ℤ}
    (hh : slopeMk χ (realVec r z) - slopeMk χ u ∈ slopeCell χ k) :
    ∃ y : Fin r → ℤ, (∀ i, |y i| ≤ (k:ℤ) + 1) ∧
      freq χ z = freq χ (floorVec u) + freq χ y := by
  obtain ⟨v,hv,hv'⟩ := hh
  have he : realVec r z - u - v ∈ slopePeriod χ := by
    apply (QuotientAddGroup.eq_zero_iff _).mp
    change slopeMk χ _ = _
    rw [map_sub,map_sub,hv,sub_self]
  obtain ⟨w,hw,hf⟩ := he
  have hfw : freq χ w = 0 := hf
  refine ⟨z-w-floorVec u,?_,by rw [map_sub,map_sub,hfw];abel⟩
  intro i
  have hi : (z i : ℝ) - u i - v i = w i := hw i
  have hz : |((z-w-floorVec u) i : ℝ)| ≤ (k:ℝ)+1 := by
    simp only [Pi.sub_apply,Int.cast_sub]
    rw [show (z i:ℝ) - w i - floorVec u i = v i + (u i - floorVec u i) by linarith]
    exact (abs_add_le _ _).trans (add_le_add (hv' i) (floor_close u i))
  exact_mod_cast hz

theorem rounded_count
    (hcov : HalvingCover (sums k B) (sums h (slopeCell χ 2)) J) :
    (k • rounded χ B).card ≤ 2^J * (2*(k+h*2)+3)^r := by
  obtain ⟨U,hu,he⟩ := hcov
  let M := k+h*2
  let Digit := ↥(Finset.Icc (-((M:ℤ)+1)) ((M:ℤ)+1))
  choose u hv using fun s : Slope χ => QuotientAddGroup.mk'_surjective (slopePeriod χ) s
  let dec := fun z : Slope χ × (Fin r → Digit) =>
    freq χ (floorVec (u z.1)) + freq χ (fun i => (z.2 i).val)
  have hsub : k • rounded χ B ⊆ (U ×ˢ univ).image dec := by
    intro x hx
    obtain ⟨z,rfl,b,hb,hz⟩ := rounded_sum hx
    obtain ⟨a,ha,hc⟩ := he b hb
    have ho : slopeMk χ (realVec r z) - slopeMk χ (u a) ∈ slopeCell χ M := by
      rw [show slopeMk χ (u a) = a from hv a,← sub_add_sub_cancel _ b a]
      rw [show (M:ℝ) = (k:ℝ) + h*2 by unfold M;push_cast;rfl]
      exact cell_add hz (cell_sums χ h 2 hc)
    obtain ⟨y,hy,hy'⟩ := cell_offset ho
    exact mem_image.mpr ⟨(a,fun i => ⟨y i,mem_Icc.mpr (abs_le.mp (hy i))⟩),
      mem_product.mpr ⟨ha,mem_univ _⟩,hy'.symm⟩
  apply ((card_le_card hsub).trans card_image_le).trans
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin]
  refine Nat.mul_le_mul hu (Nat.pow_le_pow_left ?_ _)
  simp only [Digit,Fintype.card_coe,Int.card_Icc]
  unfold M
  omega

end SlopeProof
end Cyclic.Orders.NearFour.Exact
end
