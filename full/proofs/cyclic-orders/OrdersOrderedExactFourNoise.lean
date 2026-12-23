import OrdersOrderedExactFourDefs
import OrdersNetworkNearFourGreedy
import OrdersNetworkNearFourShift
import OrdersDropNearFourExtract
import U3ShortCoordinates
import U3DenomFrequency
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {p n t r d A C : ℕ}

namespace SlopeProof
open Sharp (Grid)
variable {m N J : ℕ} {X G : Type} [AddCommGroup X] [AddCommGroup G]
  [DecidableEq X] [Fintype G]

def words (S : Finset X) (u : X →+ G) (l : ℕ) (v : G) :=
  ∃ x ∈ l • S, u x = v

omit [Fintype G] in
theorem additive {S : Finset X} (u : X →+ G) (hs : 0 ∈ S) :
    Mask.Additive (words S u) := by
  refine ⟨fun n => ⟨0,?_,map_zero _⟩,?_,?_⟩
  · simpa only [smul_zero] using nsmul_mem_nsmul (n := n) hs
  · rintro n m h v ⟨x,hx,rfl⟩
    exact ⟨_,nsmul_subset_nsmul_right hs h hx,rfl⟩
  · rintro n m _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,by rw [add_smul];exact add_mem_add hx hy,map_add _ _ _⟩

theorem entropy {S : Finset X} {u : X →+ G} {P : Law G}
    (hs : 0 ∈ S) (hc : (N • S).card ≤ 2^J) (hm : m ≤ N)
    (hp : Supported P (words S u m)) : P.H ≤ (J:ℝ)*Real.log 2 := by
  let A := (N • S).image u
  have ha : U3Network.On A P := by
    intro x hx
    obtain ⟨v,hv,e⟩ := hp x hx
    exact mem_image.mpr ⟨v,nsmul_subset_nsmul_right hs hm hv,e⟩
  have h1 : A.Nonempty := ⟨_,mem_image_of_mem u (nsmul_mem_nsmul (n := N) hs)⟩
  have h2 : Cube.len A ≤ 2^J := by
    unfold Cube.len
    exact_mod_cast (card_image_le.trans hc : A.card ≤ 2^J)
  exact ha.bound.trans ((Real.log_le_log (Cube.len_pos h1) h2).trans_eq (Real.log_pow ..))

theorem smooth {S : Finset X} (u : X →+ G)
    (hs : 0 ∈ S) (hc : (N • S).card ≤ 2^J) (hj : 1 ≤ J)
    (hm : 1001*J ≤ 2^m) (hl : J*(2^m * 2^m) ≤ N) :
    ∃ P : Law G, (convPow P J).H ≤ J*Real.log 2 ∧
      ∀ v ∈ S, ∀ j : ℕ, j ≤ 2^m → (∑ x, |P.mass (x+j•u v)-P.mass x|) ≤ 1/3 := by
  have ha := additive u hs
  have h : ∀ P, Supported P (words S u (2^m * 2^m)) → P.H < ((2^m:ℕ):ℝ) * (1/1000) := by
    intro P hp
    have h0 : 2^m*2^m ≤ N := (Nat.le_mul_of_pos_left _ hj).trans hl
    refine (entropy hs hc h0 hp).trans_lt ?_
    have h1 : (1001:ℝ)*J ≤ ((2^m:ℕ):ℝ) := by exact_mod_cast hm
    have h2 : (1:ℝ) ≤ J := by exact_mod_cast hj
    linarith only [h1,h2,mul_le_mul_of_nonneg_left U3Network.log_bounds.2
      (Nat.cast_nonneg (α := ℝ) J)]
  obtain ⟨P,hp,he⟩ := Mask.greedy (Law.pure 0) ha (2^m) (2^m) (by positivity) h
  rw [zero_conv] at he
  refine ⟨P,entropy hs hc hl (Mask.power_support ha hp J),?_⟩
  intro v hv j hj'
  apply Mask.translation
  refine (Mask.le_cap P ?_).trans he
  intro x hx
  obtain ⟨b,_,rfl⟩ := ((Law.unif Bool).map_support _ _).mp hx
  split
  · exact ⟨j • v,nsmul_subset_nsmul_right hs hj' (nsmul_mem_nsmul hv),map_nsmul _ _ _⟩
  exact ha.1 _

end SlopeProof
end Cyclic.Orders.NearFour.Exact
end
