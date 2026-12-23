import U3DenomPlaces

/-! Pair sums of digit vectors. The two divisions determining a digit
each have a one-bit carry, even when the lowest divisor is p. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.U3.Denom
open Cube (len)
open Predict (graph InBox)
set_option autoImplicit false

variable {n c d p r : ℕ} [NeZero p]


def bit (u : Bool) : ℤ := if u then 1 else 0

theorem add_carry (x y : ℕ) {k : ℕ} (hk : 0 < k) :
    ∃ u : Bool, (↑(x/k):ℤ) + (↑(y/k):ℤ) = ↑((x+y)/k) - bit u := by
  rw [Nat.add_div hk]
  by_cases h : k ≤ x%k + y%k
  · exact ⟨true,by simp [bit,h]⟩
  · exact ⟨false,by simp [bit,h]⟩

def correction (b : ℕ) (u : Bool × Bool) : ℤ := (b:ℤ)*bit u.2 - bit u.1

theorem pair_digit (x y i : ℕ) {p b : ℕ} (hp : 0 < p) (hb : 0 < b) :
    ∃ u : Bool × Bool, digit b i (x/p) + digit b i (y/p) =
      digit b i ((x+y)/p) + correction b u := by
  obtain ⟨u,hu⟩ := add_carry x y (Nat.mul_pos hp (pow_pos hb i))
  obtain ⟨v,hv⟩ := add_carry x y (Nat.mul_pos hp (pow_pos hb (i+1)))
  refine ⟨(u,v),?_⟩
  simp only [digit_eq,Nat.div_div_eq_div_mul,correction]
  linear_combination hu - (b:ℤ)*hv

theorem pair_shift {x y : ℤ} {p w : ℕ} (hx : x.natAbs ≤ p*w) (hy : y.natAbs ≤ p*w) :
    shifted p w x + shifted p w y = shifted p (w+w) (x+y) := by
  apply Int.ofNat_inj.mp
  have hxy : (x+y).natAbs ≤ p*(w+w) := by
    rw [Nat.mul_add]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add hx hy)
  rw [Int.natCast_add,shifted_cast hx,shifted_cast hy,shifted_cast hxy,Int.natCast_add]
  ring

def decode (n p : ℕ) (W : Fin r → ℕ) (x : Fin r → ℤ)
    (u : Fin (dim n W) → Bool × Bool) (j : Fin (dim n W)) : ℤ :=
  let t := position n W j
  digit (2^n) t.2.val (shifted p (W t.1+W t.1) (x t.1) / p) + correction (2^n) (u j)

theorem pair_digits (n : ℕ) (W : Fin r → ℕ) {x y : Fin r → ℤ}
    (hx : ∀ i, (x i).natAbs ≤ p*W i) (hy : ∀ i, (y i).natAbs ≤ p*W i) :
    ∃ u, digits n p W x + digits n p W y = decode n p W (x+y) u := by
  have he (t : Pos n W) : ∃ u : Bool × Bool,
      digit (2^n) t.2.val (shifted p (W t.1) (x t.1)/p) +
        digit (2^n) t.2.val (shifted p (W t.1) (y t.1)/p) =
      digit (2^n) t.2.val (shifted p (W t.1+W t.1) ((x+y) t.1)/p) + correction (2^n) u := by
    rw [Pi.add_apply, ← pair_shift (hx _) (hy _)]
    exact pair_digit _ _ _ (NeZero.pos p) (by positivity)
  choose u hu using he
  exact ⟨fun j => u (position n W j), funext fun j => hu _⟩

theorem graph_doubling (n : ℕ) {D T : Finset (ZMod p)} (hT : T ⊆ D)
    (W : Fin r → ℕ) (z : ZMod p → Fin r → ℤ)
    (hz : ∀ x ∈ D, ∀ i, (z x i).natAbs ≤ p*W i) :
    let v := fun x => digits n p W (z x)
    len (graph T v + graph T v) ≤ len (graph D z + graph D z) * 4^(dim n W) := by
  intro v
  let G := graph D z + graph D z
  let R := G ×ˢ (univ : Finset (Fin (dim n W) → Bool × Bool))
  let F := fun t : (ZMod p × (Fin r → ℤ)) × (Fin (dim n W) → Bool × Bool) =>
    (t.1.1, decode n p W t.1.2 t.2)
  have h : graph T v + graph T v ⊆ R.image F := by
    intro y hy
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    obtain ⟨u,hu⟩ := pair_digits n W (hz i (hT hi)) (hz j (hT hj))
    have hg : (i,z i)+(j,z j) ∈ G :=
      add_mem_add (mem_image_of_mem (fun x => (x,z x)) (hT hi))
        (mem_image_of_mem (fun x => (x,z x)) (hT hj))
    exact mem_image.mpr ⟨(_,u),mem_product.mpr ⟨hg,mem_univ _⟩,Prod.ext rfl hu.symm⟩
  apply ((Cube.len_mono h).trans (Cube.len_image R F)).trans_eq
  rw [Cube.len_prod]
  have hc : Fintype.card (Bool × Bool) = 4 := by decide
  simp only [len,card_univ,Fintype.card_fun,Fintype.card_fin,hc,Nat.cast_pow,Nat.cast_ofNat,G]

#print axioms pair_digits
#print axioms graph_doubling

end Cyclic.U3.Denom
end
