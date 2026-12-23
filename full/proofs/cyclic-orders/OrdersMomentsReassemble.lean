import OrdersMomentsPrepared

/-! Recombine the selected weak rows and the projected tensor. The
denominator is shared by the whole dictionary and is put on readouts. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduce
open Propagate
open Moments (Row Removal)
variable {k d e n L M B r : ℕ} {H I : Type} [AddCommGroup H] [Fintype I]

def scaledList (c : ℝ) (K : Finset (H → ℝ)) := K.image (fun f x => c * f x)

lemma scaled_dict {K : Finset (H → ℝ)} (hk : Dict e L K) (c : ℝ) :
    Dict e L (scaledList c K) := by
  refine ⟨card_image_le.trans hk.1,?_⟩
  intro u hu
  obtain ⟨f,hf,rfl⟩ := mem_image.mp hu
  exact (hk.2 f hf).scale c

lemma scaled_N {K : Finset (H → ℝ)} {S : Finset H} {z : ℝ} (h : N e L K S z) (c : ℝ) :
    N e L (scaledList c K) S (c*z) := by
  let φ : ℝ →+ ℝ := ⟨⟨fun y => c*y,mul_zero _⟩,fun x y => mul_add c x y⟩
  have he (u) (hu : u ∈ generators e K S) :
      Span (generators e (scaledList c K) S) 1 (φ u) := by
    obtain ⟨f,hf,y,hy,rfl⟩ := mem_generators.mp hu
    exact .atom (mem_generators.mpr ⟨_,mem_image_of_mem _ hf,y,hy,rfl⟩)
  exact (Span.transfer h he).mono (by rw [mul_one])

omit [AddCommGroup H] in
lemma pair_split {W : Set (Row d)} (P : Removal e B W)
    (z : Row d) (F : Fin d → H → ℝ) (x : H) :
    (P.D : ℝ) * pairFn z F x = pairFn (P.L z) F x +
      ∑ i, (P.coeff z i : ℝ) * pairFn (P.basis i).1 F x := by
  have hp := congrArg (pairHom (fun j => F j x)) (P.split z)
  simp only [map_zsmul,map_add,map_sum] at hp
  simp only [zsmul_eq_mul,Int.cast_natCast] at hp
  exact hp

lemma projected_gap {p : I → Var k → ℤ} {a : I → Row d}
    {F : Fin d → H → ℝ} {S : Set (Row d)} (P : Removal e B S)
    (h : ∀ i, Span (axes (Var k)) e (p i))
    (ha : ∀ j i, |P.coeff (a j) i| ≤ (2:ℤ)^L)
    {D : Finset (H → ℝ)} (hd : ∀ i, Local (e-1) e M D (pairFn (P.basis i).1 F))
    (c : Params k H) :
    N (e-1) (Fintype.card I + (d + (L+M))) D (points c)
      ((P.D:ℝ) * expression p a F (tuple c) - expression p (P.L ∘ a) F (tuple c)) := by
  rw [expression,expression,mul_sum,← sum_sub_distrib]
  refine N.sum (by simpa using le_two (Fintype.card I)) ?_
  intro j _
  rw [pair_split P,Function.comp_apply,add_sub_cancel_left]
  refine N.sum (by simpa using P.rank_le.trans (le_two d)) ?_
  intro l _
  exact (hd l _ _ (by simpa using span_lin (h j) (fun i =>
    (Span.atom (tuple_points (c := c) i))))).zsmul (ha j l)

lemma vertex_sum (w : Params k H → Word k → Row d) (F : Fin d → H → ℝ) (c : Params k H)
    (b : ℝ) :
    topValue (fun j x => b * F j x) (fun j q t => w q t j) c =
      b * expression vertex (w c) F (tuple c) := by
  simp only [topValue,expression,vertex_eval,pairFn,pair,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def finishBits (e k R M L : ℕ) :=
  evalSize (e+k+1) e M L L (L+2^k) + (L+(L+(L+R))) + (coeff e).natAbs + 2

lemma eval_compare {p : I → Var k → ℤ} {a : I → Row d} {w : Word k → Row d}
    {F : Fin d → H → ℝ} {D : Finset (H → ℝ)}
    (hf : Prepared e (e+k+1) M F D)
    (h : Bounded p a e L) (hw : ∀ t j, |w t j| ≤ (2:ℤ)^L)
    (ht : series (e := e) vertex w = series p a)
    (hi : Fintype.card I ≤ L) (hd : d ≤ L) (c : Params k H) :
    N (e-1) (evalSize (e+k+1) e M L L (L+2^k)+1) D (points c)
      (coeff e • expression p a F (tuple c) - coeff e • expression vertex w F (tuple c)) := by
  have hb : Bounded vertex w (e+k+1) L :=
    ⟨fun t => (vertex_span t).mono (by omega),hw⟩
  let m := evalSize (e+k+1) e M L L (L+2^k)
  have h₁ := (hf.apply (by omega) (h.weaken (by omega) le_rfl) c).mono
    (show _ ≤ m by unfold m evalSize; have hp := Nat.zero_le (2^k);omega)
  have h₂ := (hf.apply (by omega) hb c).mono (show _ ≤ m by
    unfold m evalSize; simp only [Word,Fintype.card_finset,Fintype.card_fin]; omega)
  rw [ht] at h₂
  have hg := h₁.sub h₂
  rw [sub_sub_sub_cancel_right] at hg
  exact hg

end Reduce
#print axioms Reduce.eval_compare
end Cyclic.Orders.Agreement
end
