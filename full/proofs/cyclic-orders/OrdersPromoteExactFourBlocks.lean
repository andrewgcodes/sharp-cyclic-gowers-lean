import OrdersPromoteExactFourCarry

/-! Extrapolate a covering estimate by batching binary positions.
The carry error is linear in the number of inputs per level. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.Halve
open Finset
open scoped Classical Pointwise
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {A V : Set G} {J n b q d : ℕ}

lemma amplify {u r : ℕ} {x : G} (hx : x ∈ sums r A) : u • x ∈ sums (u*r) A := by
  rw [sums_mul]
  exact sums_point hx u

lemma bits_mass (J q : ℕ) :
    J + 2*((2^q-1)*J) = (2^(q+1)-1)*J := by
  have hp : 1 ≤ 2^q := Nat.one_le_two_pow
  rw [← Nat.mul_assoc,pow_succ,show 2^q*2-1 = 1+2*(2^q-1) by omega,add_mul,one_mul]

theorem block (ha : SymmZero A) (hv : SymmZero V) (hc : HalvingCover (sums b A) V J)
    (hb : J+1 ≤ b) (q : ℕ) {x : G} (hx : x ∈ sums n A) :
    ∃ y ∈ sums ((2^q-1)*J) A, ∃ z ∈ sums (n/2^q) A,
      ∃ e ∈ sums (2*n*q) V, x = y + (2^q:ℕ) • z + e := by
  induction q generalizing n x with
  | zero => exact ⟨0,sums_null ha.1 _,x,by simpa using hx,0,sums_null hv.1 _,by simp⟩
  | succ q ih =>
    obtain ⟨y,hy,w,hw,e,he,rfl⟩ := carry ha hv hc hb hx
    obtain ⟨y',hy',z,hz,e',he',rfl⟩ := ih hw
    have hh : 2*(2*(n/2)*q)+2*n ≤ 2*n*(q+1) := by
      have ht := Nat.mul_le_mul_right q (show 2*(n/2) ≤ n by omega)
      rw [mul_add,mul_one,mul_assoc 2 n q]
      omega
    refine ⟨y+2 • y',?_,z,?_,2 • e'+e,sums_order hv.1 hh (sums_join (amplify he') he),?_⟩
    · rw [← bits_mass]
      exact sums_join hy (amplify hy')
    · rw [pow_succ',← Nat.div_div_eq_div_mul];exact hz
    rw [smul_add,smul_add,pow_succ',mul_smul]
    abel

lemma block_cost (q d n : ℕ) (hn : 1 ≤ n) :
    1 + 2^q * (d*(2*q+1)*(n/2^q)) + 2*n*q ≤ (d+1)*(2*q+1)*n := by
  have ht := Nat.mul_le_mul_left (d*(2*q+1)) (Nat.mul_div_le n (2^q))
  rw [← Nat.mul_assoc, Nat.mul_comm (2^q) (d*(2*q+1)), Nat.mul_assoc]
  calc
    _ ≤ n + d*(2*q+1)*n + 2*n*q := Nat.add_le_add (Nat.add_le_add hn ht) le_rfl
    _ = _ := by ring

theorem extrapolate (ha : SymmZero A) (hv : SymmZero V) (hc : HalvingCover (sums b A) V J)
    (hb : J+1 ≤ b) (hq : (2^q-1)*J ≤ b) (hn : n < (2^q)^d) :
    HalvingCover (sums n A) (sums (d*(2*q+1)*n) V) (d*J) := by
  induction d generalizing n with
  | zero =>
    have he : n = 0 := by simpa using hn
    rw [he,sums_zero]
    exact HalvingCover.single (fun _ h => by rw [show _ = (0:G) from h];exact sums_null hv.1 _)
  | succ d ih =>
    by_cases ht : n = 0
    · rw [ht,sums_zero]
      exact HalvingCover.single (fun _ h => by rw [show _ = (0:G) from h];exact sums_null hv.1 _)
    have hp : n/2^q < (2^q)^d := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      rwa [pow_succ] at hn
    obtain ⟨U,hU,hu⟩ := hc
    obtain ⟨W,hW,hw⟩ := ih hp
    let F := U + W.image (fun z => (2^q:ℕ) • z)
    have hf : F.card ≤ 2^((d+1)*J) := by
      rw [Nat.add_mul,one_mul,add_comm _ J,pow_add]
      exact card_add_le.trans (Nat.mul_le_mul hU (card_image_le.trans hW))
    refine ⟨F,hf,fun x hx => ?_⟩
    obtain ⟨y,hy,z,hz,e,he,rfl⟩ := block ha hv ⟨U,hU,hu⟩ hb q hx
    obtain ⟨u,hu,hy'⟩ := hu y (sums_order ha.1 hq hy)
    obtain ⟨w,hw,hz'⟩ := hw z hz
    refine ⟨u + (2^q:ℕ) • w,add_mem_add hu (mem_image_of_mem _ hw),?_⟩
    rw [show y + (2^q:ℕ) • z + e - (u + (2^q:ℕ) • w) =
      y-u + (2^q:ℕ) • (z-w) + e by rw [smul_sub];abel]
    apply sums_order hv.1 (block_cost _ _ _ (Nat.pos_of_ne_zero ht))
    exact sums_join (sums_join (by rwa [sums_one]) (amplify hz')) he

#print axioms block
#print axioms extrapolate
end Cyclic.Orders.NearFour.Exact.Halve
end
