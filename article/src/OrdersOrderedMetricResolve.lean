import OrdersOrderedMetricFree
import OrdersOrderedMetricRows

/-! A projection annihilating bounded coordinate witnesses gives an
exact split table. The scope of the claim includes arbitrary output
dimensions, entry-dependent denominators and zero metric radius. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Ordered
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H U V W : Type} {m r n j l L K : ℕ}

open Short Denom.Exact Network.RankBound
namespace Resolve

variable [AddCommGroup V] [AddCommGroup U]
def via (C : Balls V) (D : Balls U) (M : U →+ V) (k : ℕ) (v : V) (u : U) :=
  D.near k u ∧ C.near k (v-M u)

theorem via_relation (C : Balls V) (D : Balls U) (M : U →+ V) : Relation (via C D M) where
  mono h hn := ⟨D.mono hn h.1,C.mono hn h.2⟩
  add h g := ⟨D.triangle h.1 g.1,by rw [map_add,add_sub_add_comm];exact C.triangle h.2 g.2⟩
  sub h g := ⟨D.minus h.1 g.1,by rw [map_sub,sub_sub_sub_comm];exact C.minus h.2 g.2⟩

theorem cost {c J : ℕ} (hL : 2 ≤ L) (hn : n ≤ L) (hj : j ≤ J*n)
    (hc : 4*J+2 ≤ c) : (L+1)*(j+j) ≤ L^c := by
  have hu : 4*J ≤ L^(4*J) := (Nat.lt_pow_self hL).le
  calc
    (L+1)*(j+j) ≤ (2*L)*(J*L+J*L) := Nat.mul_le_mul (by omega)
      (Nat.add_le_add (hj.trans (Nat.mul_le_mul_left J hn)) (hj.trans (Nat.mul_le_mul_left J hn)))
    _ = 4*J*L^2 := by ring
    _ ≤ L^(4*J)*L^2 := Nat.mul_le_mul_right _ hu
    _ ≤ L^c := by rw [← pow_add];exact Nat.pow_le_pow_right (by omega) hc

theorem lower {c J t d e : ℕ} [Module ℚ V] {B : Balls V} {P : Fin e → V}
    {M : (Fin d → ℚ) →ₗ[ℚ] V} {π : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ)}
    (hL : 2 ≤ L) (hn : n ≤ L) (hj : j ≤ J*n) (hc : 4*J+2 ≤ c)
    (hp : ∀ u, SmallVec (2^(L^c)) u → Thick B (L^c*t) (RBox (L^c) P) (M u) → π u = 0)
    {v : V} {u : Fin d → ℚ}
    (h : via (combined B t L P) (words L (std d)) M.toAddMonoidHom j v u)
    (hv : (combined B t L P).near j v) : π u = 0 := by
  have hs := cost hL hn hj hc
  have hu : (combined B t L P).near (j+j) (M u) := by
    have hh := (combined B t L P).minus hv h.2
    rwa [sub_sub_cancel] at hh
  have hj' : j+j ≤ L^c := (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans hs
  refine hp u (((standard _).mp (near_box h.1)).bits_mono
    ((Nat.mul_le_mul_left _ (Nat.le_add_right j j)).trans hs)) ?_
  exact (from_combined hu).mono (Nat.mul_le_mul_right _ hj') (fun _ h => h.mono hs)

end Resolve

theorem resolve (m r : ℕ) : ∃ c : ℕ, 1 ≤ c ∧ ResolveAt m r c := by
  let J := 2^r * (2 * (2^m * 6))
  let c := 8^m * 8^(r+1) + 4*J + 32
  have hc : 4*J+2 ≤ c := by unfold c;omega
  have hc' : 8^m * 8^(r+1) ≤ c := by unfold c;omega
  have h32 : 32 ≤ c := by unfold c;omega
  refine ⟨c,by omega,?_⟩
  intro n L t d e hn hL _ H V _ _ _ _ B hB P F U T hf ht he π hp
  let C := combined B t L P
  let D := words L (std d)
  have hl := hn.trans hL
  have h32' := Nat.pow_le_pow_right (show 0 < L by omega) h32
  have hx (p) : ShortX L n (fun x z => π (T p x z)) :=
    Resolve.free hB hl (hf.base p).1 U (T p) (ht p) (he p) π
      (fun v hv hh => hp v (hv.bits_mono h32') (hh.mono (Nat.mul_le_mul_right _ h32')
        (fun _ h => h.mono h32')))
  refine ⟨?_,fun p => (hx p).mono (Nat.le_mul_of_pos_left _ (by omega)) (Nat.le_self_pow (by omega) _)⟩
  have htab : Table m r n L (C.near n) F :=
    hf.mono le_rfl le_rfl (fun _ h => C.mono (by omega : 1 ≤ n) (to_combined h))
  have hu (p x z) : Resolve.via C D U.toAddMonoidHom n (F p x z) (T p x z) :=
    ⟨D.mono (by omega : 1 ≤ n) (near_one ((standard _).mpr (ht p x z))),
      C.mono (by omega : 1 ≤ n) (to_combined (he p x z))⟩
  have hg := Resolve.split (Resolve.via_relation C D U.toAddMonoidHom) π.toAddMonoidHom htab hu
    (fun p => Resolve.short_regular (hx p)) (by
      intro j hj v u h hh
      exact Resolve.lower hl hL (J := J) (by simpa only [J,mul_assoc] using hj) hc hp h hh)
  exact hg.mono (by rw [← mul_assoc];exact Nat.mul_le_mul_right _ hc')

#check resolve
#print axioms resolve
end Cyclic.Orders.Coefficients
end
