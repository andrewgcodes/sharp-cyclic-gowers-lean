import OrdersMomentsVertex
import OrdersMomentsRates

/-! Apply one rectangular pivot to the actual split-tensor rows, before
choosing any primitive. Both sides of its integer identity are bounded. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduce
open Moments (Row Removal grow tail)
variable {k d e n L B : ℕ} {I H : Type} [Fintype I] [AddCommGroup H]

def Weak (e : ℕ) (p : I → Var k → ℤ) (a : Params k H → I → Row d)
    (G : Fin k → Params k H → H → Prop) : Set (Row d) :=
  {z | ∃ i c b, G i c b ∧ ∃ t : Fin e → Vars k,
    series (tripleForms i p) (tripleRows (a (grow i c b)) (a c) (a (tail i c b))) t = z}

def weakBits (e k n L : ℕ) := symBits e ((k+2)*n) (L+(L+L)) L

lemma three_card (h : Fintype.card I ≤ L) : Fintype.card (Three I) ≤ L+(L+L) := by
  simpa [Three] using Nat.add_le_add h (Nat.add_le_add h h)

lemma weak_bound {p : I → Var k → ℤ} {a : Params k H → I → Row d}
    {G : Fin k → Params k H → H → Prop}
    (hc : Fintype.card I ≤ L) (h : ∀ c, Bounded p (a c) n L)
    (w : Weak e p a G) (j : Fin d) :
    (w.val j).natAbs ≤ 2^weakBits e k n L := by
  obtain ⟨_,i,c,b,_,t,rfl⟩ := w
  have he := triple_bound i (h (grow i c b)) (h c) (h (tail i c b))
  apply (he.series_le t j).trans
  unfold weakBits symBits
  rw [pow_add,pow_add,mul_assoc]
  exact Nat.mul_le_mul ((three_card hc).trans (Propagate.le_two _))
    (Nat.mul_le_mul_right _ (Propagate.le_two _))

lemma projection {S : Set (Row d)} (e : ℕ)
    (h : ∀ w : S, ∀ j, (w.val j).natAbs ≤ B) : Nonempty (Removal e B S) := by
  have h₁ (w : S) (j) : (w.val j).natAbs ≤ Moments.rowBound e B :=
    (h w j).trans ((Nat.le_add_right B _).trans (Nat.le_add_left _ _))
  obtain ⟨p⟩ := Short.exists_pivot (fun w : S => w.1) h₁
  refine ⟨⟨p.k,p.le,p.row,p.D,p.D_pos,p.D_le,p.proj.mulVecLin.toAddMonoidHom,p.coeff,
    fun x hx => p.proj_kills ⟨x,hx⟩,fun x hx j => p.proj_vec_le x hx j,
    fun x hx i => p.coeff_le_of x hx i,?_⟩⟩
  intro x
  change _ = p.proj.mulVec x + _
  rw [p.proj_mulVec,Matrix.vecMul_eq_sum]
  exact (sub_add_cancel _ _).symm

lemma projected_test {p : I → Var k → ℤ} {a : Params k H → I → Row d}
    {G : Fin k → Params k H → H → Prop} (D : Removal e B (Weak e p a G))
    (i : Fin k) (c : Params k H) (b : H) (h : G i c b) :
    Test e p (fun q => D.L ∘ a q) i c b := by
  intro t
  have he := D.kills (series (tripleForms i p) (tripleRows (a (grow i c b))
    (a c) (a (tail i c b))) t) ⟨i,c,b,h,t,rfl⟩
  rw [triple_series] at he ⊢
  simpa only [series,map_sub,map_add,map_sum,map_zsmul,Function.comp_apply] using he

lemma proj_le {S : Set (Row d)} (P : Removal e (2^B) S) (hd : d ≤ B)
    {z : Row d} (hz : ∀ i, |z i| ≤ (2:ℤ)^B) :
    (∀ i, |P.L z i| ≤ (2:ℤ)^MSize.bits e 0 B) ∧
    (∀ i, |P.coeff z i| ≤ (2:ℤ)^MSize.bits e 0 B) := by
  have he (j) : (z j).natAbs ≤ 2^B := by
    exact_mod_cast (show ((z j).natAbs:ℤ) ≤ (2:ℤ)^B by simpa using hz j)
  have hb : Moments.projectBound e d (2^B) ≤ 2^MSize.bits e 0 B := by
    have ht := MSize.lift_bound e 0 hd
    simp only [Moments.volume,pow_zero,one_mul] at ht
    exact_mod_cast ht
  have hh (z : ℤ) (h : z.natAbs ≤ Moments.projectBound e d (2^B)) :
      |z| ≤ (2:ℤ)^MSize.bits e 0 B := by
    simpa using (Nat.cast_le (α := ℤ)).mpr (h.trans hb)
  refine ⟨fun i => hh _ (P.size z he i),fun i => hh _ ((P.small z he i).trans ?_)⟩
  unfold Moments.projectBound
  rw [mul_comm (2^B)]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Short.height_le_bound)

def projectBits (e k n L : ℕ) := MSize.bits e 0 (weakBits e k n L)

omit [Fintype I] in
lemma projection_bounds {S : Set (Row d)} (P : Removal e (2^weakBits e k n L) S)
    (hd : d ≤ L) {p : I → Var k → ℤ} {a : I → Row d} (h : Bounded p a n L) :
    Bounded p (P.L ∘ a) n (projectBits e k n L) ∧
      ∀ j i, |P.coeff (a j) i| ≤ (2:ℤ)^projectBits e k n L := by
  have hL : L ≤ weakBits e k n L := Nat.le_add_left _ _
  have he (j) := proj_le P (hd.trans hL) (z := a j) (fun i =>
    (h.2 j i).trans (pow_le_pow_right₀ (by norm_num) hL))
  exact ⟨⟨h.1,fun j => (he j).1⟩,fun j => (he j).2⟩

end Reduce
#print axioms Reduce.projection_bounds
end Cyclic.Orders.Agreement
end
