import OrdersOrderedNearFourReal
noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open Finset
open Cube (len pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n a c r s d : ℕ} {V G : Type}

namespace GraphLift
open Counting U3.Predict
open scoped Pointwise
variable [NeZero p] [AddCommGroup G]

theorem quadruple_energy {D : ZMod p → Prop} {q : ZMod p → G}
    (h : eps n ≤ pr (Quadruples D q)) :
    size (ZMod p)^3/(2:ℝ)^n ≤ Cube.energy D q := by
  rw [Cube.le_pr,size_prod,size_prod,← pow_two,← pow_succ',eps,one_div,inv_mul_eq_div] at h
  refine h.trans (num_inj (fun z => ((z.1,z.2.2),(z.1+z.2.1-z.2.2,z.2.1))) ?_ ?_)
  · rintro ⟨a,u,v⟩ ⟨ha,_,_,_,he⟩
    refine ⟨ha,by dsimp;abel,?_⟩
    exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm _ _))
  · rintro ⟨a,u,v⟩ ⟨b,x,y⟩ _ _ he
    simp only [Prod.mk.injEq] at he
    rw [he.1.1,he.1.2,he.2.2]

theorem graph_bsg {D : ZMod p → Prop} {q : ZMod p → G} (hn : 1 ≤ n)
    (h : eps n ≤ pr (Quadruples D q)) :
    ∃ S : Finset (ZMod p), (∀ x ∈ S, D x) ∧ (p:ℝ) / 2^(72*n) ≤ len S ∧
      len (graph S q + graph S q) ≤ 2^(72*n) * len S := by
  obtain ⟨S,hS,hs,hd⟩ := Cube.graph_piece D q _ (by positivity) (quadruple_energy h)
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hm : (p:ℝ)/2^(72*n) ≤ len S := by
    rw [size,ZMod.card,show (8:ℝ) = 2^3 by norm_num,← pow_add] at hs
    exact (div_le_div_of_nonneg_left hp.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))).trans
      ((div_le_iff₀' (by positivity)).mpr hs)
  refine ⟨S,hS,hm,?_⟩
  have hpos : 0 < len S := (div_pos hp (by positivity)).trans_le hm
  let : DecidableEq (ZMod p) := fun x y => Classical.propDecidable (x=y)
  let T := Cube.points q S
  have he : len T = len S := Cube.len_points _ _
  have hh : len (T-T) / len T ≤ (2:ℝ)^(36*n) := by
    rw [he,div_le_iff₀ hpos]
    refine hd.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_)
    rw [← mul_assoc,← pow_mul, show (8388608:ℝ) = 2^23 by norm_num,
      show (8:ℝ) = 2^3 by norm_num,← pow_add,← pow_add,← pow_add]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) hpos.le
  have ht := Cube.plunnecke T (card_pos.mp (Nat.cast_pos.mp (hpos.trans_eq he.symm))) 2 0
  simp only [two_smul,zero_smul,sub_zero,Nat.add_zero] at ht
  have h' : len (T+T) ≤ 2^(72*n) * len S := by
    refine ht.trans ?_
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg
      (Cube.len_nonneg _) (Cube.len_nonneg _)) hh 2) (Cube.len_nonneg _)).trans
    rw [he,← pow_mul,show 36*n*2 = 72*n by omega]
  exact changeDec S (fun x => (x,q x)) _ _ _ h'

end GraphLift
end Cyclic.Orders.NearFour
end
