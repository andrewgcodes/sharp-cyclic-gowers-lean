import OrdersNetworkNearFourAnchorWord
import OrdersReturnNearFourStack

/-! One multiplier works at all three labels. Only the product is
frozen, with no restriction on the tuple of other tags. -/

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {I J : Type} {p r l j a b q n : ℕ} [NeZero p] {Y : ZMod p → Vec r}

namespace AnchorRead
variable (G : GridSplit l j Y)

def Generates (q c : ℕ) (f : ZMod p → I) :=
  ∀ H : ℕ, 1 ≤ H → ∀ z : Fin r → ℤ, (∀ i, |z i| ≤ (H:ℤ)*G.M i) →
    ∃ w : Formal (ZMod p), w.Valid f ∧ w.length ≤ H*2^c ∧
      w.eval Y = q • ∑ i, z i • G.β i

lemma simultaneous (f : Fin 3 → ZMod p → I) (hf : ∀ i, (Cube.values (f i)).card ≤ 2^l) :
    ∃ q, 1 ≤ q ∧ q ≤ 2^(3*j) ∧ ∀ i, Generates G q (4*j) (f i) := by
  choose u hu hv hg using fun i => G.generate (f i) (hf i)
  let q := ∏ i, u i
  have hp : 0 < q := prod_pos (fun i _ => hu i)
  have hb : q ≤ 2^(3*j) := by
    apply (prod_le_prod' (s:=univ) (fun i _ => hv i)).trans
    rw [prod_const,card_univ,Fintype.card_fin,← pow_mul,mul_comm j]
  refine ⟨q,hp,hb,?_⟩
  intro i H hH z hz
  obtain ⟨w,hw,hl,he⟩ := hg i H hH z hz
  obtain ⟨m,hm⟩ : u i ∣ q := dvd_prod_of_mem u (mem_univ i)
  have hs : m ≤ q := by rw [hm];exact Nat.le_mul_of_pos_left _ (hu i)
  refine ⟨m • w,hw.nsmul m,?_,?_⟩
  · rw [Formal.length_nsmul]
    exact (Nat.mul_le_mul (hs.trans hb) hl).trans_eq (by
      rw [show 4*j = j+3*j by omega,pow_add];ring)
  · rw [Formal.eval_nsmul,he,← mul_smul,mul_comm m,← hm]

theorem freeze {Ω : Type} [Fintype Ω] [Nonempty Ω] (E : Ω → Prop) (hE : eps n ≤ pr E)
    (f : Fin 3 → Ω → ZMod p → I) (hf : ∀ i z, (Cube.values (f i z)).card ≤ 2^l) :
    ∃ (q : ℕ) (E' : Ω → Prop), 1 ≤ q ∧ q ≤ 2^(3*j) ∧
      (∀ z, E' z → E z) ∧ eps (n+3*j) ≤ pr E' ∧
      ∀ i z, E' z → Generates G q (4*j) (f i z) := by
  choose u hu hv ht using fun z => simultaneous G (fun i => f i z) (fun i => hf i z)
  let key (z : Ω) : Fin (2^(3*j)) := ⟨u z - 1,by have := hu z;have := hv z;omega⟩
  obtain ⟨v,hv'⟩ := Return.pigeon E key hE
  obtain ⟨x,_,hx⟩ := Cube.pr_exists ((eps_pos _).trans_le hv')
  refine ⟨u x,_,hu x,hv x,fun _ h => h.1,hv',?_⟩
  intro i z hz
  have he : u z - 1 = u x - 1 := congrArg Fin.val (hz.2.trans hx.symm)
  rw [show u x = u z by have := hu x;have := hu z;omega]
  exact ht z i

#print axioms freeze
end AnchorRead

end Cyclic.Orders.NearFour
end
