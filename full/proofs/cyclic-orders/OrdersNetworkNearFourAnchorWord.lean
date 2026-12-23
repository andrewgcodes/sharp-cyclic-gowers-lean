import OrdersReturnNearFourBridgeDefs

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {I J : Type} {p r l j a b q n : ℕ} [NeZero p] {Y : ZMod p → Vec r}

namespace AnchorRead

variable {V : Type} [AddCommGroup V] {f : ZMod p → I} {g : ZMod p → J}
    {F : ZMod p → V} {v : V}

lemma up (h : WordSplit n F f g v) (hl : n ≤ a) : WordSplit a F f g v := by
  obtain ⟨u,w,hu,hw,hi,hj,he⟩ := h
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hl
  exact ⟨_,_,hu,hw,hi.trans hpow,hj.trans hpow,he⟩

lemma multiple (h : WordSplit n F f g v) (ha : a ≤ 2^b) :
    WordSplit (b+n) F f g (a • v) := by
  obtain ⟨u,w,hu,hw,hi,hj,rfl⟩ := h
  refine ⟨_,_,hu.nsmul a,hw.nsmul a,?_,?_,?_⟩
  · rw [Formal.length_nsmul,pow_add]; exact Nat.mul_le_mul ha hi
  · rw [Formal.length_nsmul,pow_add]; exact Nat.mul_le_mul ha hj
  rw [Formal.eval_nsmul,Formal.eval_nsmul,smul_add]

lemma collect {m : ℕ} (s : Fin m → V) (h : ∀ i, WordSplit a F f g (s i))
    (hm : m ≤ 2^b) : WordSplit (b+a) F f g (∑ i, s i) := by
  unfold WordSplit at h
  choose u w hu hw hi hj he using h
  have hh (z : Fin m → Formal (ZMod p)) (hz : ∀ i, (z i).length ≤ 2^a) :
      Formal.length (∑ i, z i) ≤ 2^(b+a) := by
    apply (Formal.length_sum _ _).trans
    apply (sum_le_sum (fun i _ => hz i)).trans
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,pow_add]
    exact Nat.mul_le_mul_right _ hm
  exact ⟨_,_,Formal.Valid.sum (fun i _ => hu i),Formal.Valid.sum (fun i _ => hw i),
    hh u hi,hh w hj,by rw [Formal.eval_sum,Formal.eval_sum,← sum_add_distrib]
                       exact sum_congr rfl fun i _ => he i⟩

variable (G : GridSplit l j Y)

lemma coordinates (w : Formal (ZMod p)) :
    w.eval Y = G.U (w.eval G.T) + ∑ i, w.eval G.δ i • G.β i := by
  let R := fun x => ∑ i, G.δ x i • G.β i
  have hY : Y = (fun x => G.U (G.T x)) + R := funext G.decomp
  refine (congrArg (Formal.eval w) hY).trans ?_
  rw [Formal.eval_add_fun,Formal.eval_map]
  refine congrArg (G.U (w.eval G.T) + ·) ?_
  let L : (Fin r → ℤ) →+ Vec r :=
    AddMonoidHom.mk' (fun z => ∑ i, z i • G.β i)
      (fun x y => by simp only [Pi.add_apply,add_smul,sum_add_distrib])
  exact w.eval_map L G.δ

lemma coordinate_bound (w : Formal (ZMod p)) (i) :
    |w.eval G.δ i| ≤ 2 * (w.length:ℤ) * G.M i := by
  rw [Formal.eval_apply,Formal.eval]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (g:=fun z => ((w z).natAbs:ℤ) * (2*(G.M i:ℤ))) (fun z _ => ?_)).trans
  · rw [← sum_mul,Formal.length,Nat.cast_sum]; exact le_of_eq (by ring)
  · rw [zsmul_eq_mul,Int.cast_id,abs_mul,Int.abs_eq_natAbs]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      ((add_le_add (G.short _ _) (G.short _ _)).trans_eq (two_mul _).symm)) (by positivity)

#print axioms coordinates
#print axioms coordinate_bound
end AnchorRead

end Cyclic.Orders.NearFour
end
