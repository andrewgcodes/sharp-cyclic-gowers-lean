import OrdersOrderedNearFourPlane
noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open Finset
open Cube (len pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n a c r s d : ℕ} {V G : Type}

namespace GraphLift
open U3Network U3.Lifts U3.Short U3.Predict Module
open scoped Pointwise

def Wide (m n : ℕ) (A : Finset (ZMod p)) (q : ZMod p → ℕ) : Prop :=
  ∃ r ≤ m*n, ∃ D ⊆ A, ∃ (W : Fin r → ℕ) (z : ZMod p → Fin r → ℤ)
      (u v : Fin r → ZMod p) (C : ℝ) (α : Fin r → ℝ),
    (p:ℝ)/2^(m*n) ≤ len D ∧ (∏ i, (1+W i)) ≤ 2^(m*n^2) ∧
    len (graph D z + graph D z) ≤ 2^(m*n)*len D ∧
    (∀ x ∈ D, ∀ i, (z x i).natAbs ≤ p*W i) ∧
    (∀ x ∈ D, ∀ i, (z x i : ZMod p) = u i + v i*x) ∧
    ∀ x ∈ D, (q x:ℝ) = C + ∑ i, α i * (z x i:ℝ)

variable [NeZero p]
theorem coordinates {ι : Type} [Fintype ι] (hp : Nat.Prime p)
    (A D : Finset (ZMod p)) (q : ZMod p → ℕ) (u : ZMod p → ι → ℤ)
    (a j : ι) (L : Submodule ℤ (ι → ℤ)) (R : ℝ) (hR : 0 < R)
    (ha : ∀ x ∈ D, (u x a : ZMod p) = x)
    (hj : ∀ x ∈ D, u x j = (q x : ℤ))
    (hL : ∀ x ∈ D, ∀ y ∈ D, u x - u y ∈ L)
    (hu : ∀ x ∈ D, ∀ y ∈ D, ∀ i, |(u x i : ℝ) - u y i| ≤ R)
    (hr : finrank ℤ L ≤ c*n)
    (hdoub : len (graph D u + graph D u) ≤ 2^(c*n)*len D)
    (hdens : (p : ℝ)/2^(c*n) ≤ len D) (hDA : D ⊆ A)
    (hcount : (box (K p a L) R).ncard ≤ 2^(c*n^2)) :
    Wide (cost c) n A q := by
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp.pos
  have hpos : 0 < len D := lt_of_lt_of_le (by positivity) hdens
  obtain ⟨x₀,h₀⟩ := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp hpos)
  obtain ⟨b,W,_,hw,hb⟩ := widths (K p a L) R hR
  have hdim := (K_rank p a L).trans hr
  let w := fun x => asMem L (u x - u x₀)
  let z := fun x i => b.repr (scale p a L (w x)) i
  have ew (x) (hx : x ∈ D) : (w x).val = u x - u x₀ := asMem_val (hL x hx _ h₀)
  choose v hv using fun i => horizontal_factor hp (b.coord i)
  refine ⟨_,hdim.trans (Nat.mul_le_mul_right _ (cost_ge c)),D,hDA,W,z,
    fun i => -(v i*x₀),v,(q x₀:ℝ),fun i => ((b i).val j : ℝ) / p,?_,?_,?_,?_,?_,?_⟩
  · exact (div_le_div_of_nonneg_left hp'.le (by positivity) (cost_two c n)).trans hdens
  · exact hw.trans (cost_width hdim hcount)
  · exact (graph_transport D u b x₀ h₀ hL).trans
      (hdoub.trans (mul_le_mul_of_nonneg_right (cost_two c n) (Cube.len_nonneg D)))
  · intro x hx
    apply hb p hp.pos
    intro i
    rw [scale_val,ew x hx,Pi.sub_apply,Int.cast_mul,Int.cast_natCast,Int.cast_sub,abs_mul,
      abs_of_pos hp']
    exact mul_le_mul_of_nonneg_left (hu x hx _ h₀ i) hp'.le
  · intro x hx i
    have h : (z x i : ZMod p) = v i * ((w x).val a : ZMod p) := hv i _
    rw [h,ew x hx,Pi.sub_apply,Int.cast_sub,ha _ hx,ha _ h₀]
    ring
  · intro x hx
    have he := graph_readout hp.pos b (w x) j
    rw [ew x hx,Pi.sub_apply,hj _ hx,hj _ h₀,Int.cast_sub,
      Int.cast_natCast,Int.cast_natCast] at he
    exact sub_eq_iff_eq_add'.mp he

theorem wide_of_patch {Q : ℕ} [NeZero Q] (hp : Nat.Prime p) (hn : 2 ≤ n)
    (A : Finset (ZMod p)) (q : ZMod p → ℕ)
    (ha : (p:ℝ)/2^(a*n) ≤ len A) (e : p ∣ Q) (f : ZMod p → Plane Q)
    (hx : ∀ x, ZMod.castHom e (ZMod p) (f x).1 = x)
    (hy : ∀ x, (f x).2.val = q x) (P : Patch c n (A.image f))
    (hd : len (A.image f + A.image f) ≤ 2^(a*n)*len A) :
    Wide (cost (bound a c)) n A q := by
  have hf : Function.Injective f := Function.LeftInverse.injective
    (g := fun x : Plane Q => ZMod.castHom e (ZMod p) x.1) hx
  let D := A.filter (fun x => f x ∈ P.T)
  let u := fun x => lift P.Ω P.o (f x)
  obtain ⟨ht,he⟩ := len_pull A f hf P.sub
  have hmass : len A / 2^(c*n) ≤ len D := by
    rw [show len D = len P.T from he]
    simpa only [len,card_image_of_injective _ hf] using P.mass
  have hmem (x) (h : x ∈ D) : f x ∈ P.T := (mem_filter.mp h).2
  have hinj : Set.InjOn (fun x : Plane Q => ZMod.castHom e (ZMod p) x.1) (P.T : Set _) := by
    intro x h y k hxy
    obtain ⟨x,_,rfl⟩ := mem_image.mp (P.sub h)
    obtain ⟨y,_,rfl⟩ := mem_image.mp (P.sub k)
    simp only [hx] at hxy
    exact congrArg f hxy
  refine coordinates (c := bound a c) hp A D q u (.inl false) (.inl true)
    P.lat ((Q:ℝ)/32) (by have := NeZero.pos Q;positivity) ?_ ?_
    (fun x hx y hy => P.lat_sub (hmem _ hx) (hmem _ hy))
    (fun x hx y hy => P.small _ (hmem _ hx) _ (hmem _ hy))
    (P.rank.trans (Nat.mul_le_mul_right _ (by unfold bound;omega))) ?_ ?_ (filter_subset _ _)
    (kernel_count P e a hn hinj)
  · intro x _
    change (((f x).1.val:ℤ) : ZMod p) = x
    have h := congrArg (ZMod.castHom e (ZMod p)) (ZMod.natCast_zmod_val (f x).1)
    rw [Int.cast_natCast,← map_natCast (ZMod.castHom e (ZMod p))]
    exact h.trans (hx x)
  · intro x _
    change ((f x).2.val:ℤ) = q x
    rw [hy]
  · have hsum : len (graph D u + graph D u) ≤ len (A.image f + A.image f) := by
      apply le_trans _ (Cube.len_mono (add_subset_add P.sub P.sub))
      rw [← show D.image f = P.T from ht]
      apply sum_images
      intro x hx' y hy' z hz t ht' h
      apply Prod.ext
      · have h' := congrArg (fun z : Plane Q => ZMod.castHom e (ZMod p) z.1) h
        simpa only [Prod.fst_add,map_add,hx] using h'
      exact preserve P.small (hmem _ hx') (hmem _ hy') (hmem _ hz) (hmem _ ht') h
    apply (hsum.trans hd).trans
    have he' := (div_le_iff₀' (by positivity)).mp hmass
    apply (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ (2:ℝ)^(a*n))).trans
    rw [← mul_assoc,← pow_add,← Nat.add_mul]
    exact mul_le_mul_of_nonneg_right (power_up (by unfold bound;omega) _) (Cube.len_nonneg _)
  · apply le_trans _ ((div_le_div_of_nonneg_right ha (by positivity :
      0 ≤ (2:ℝ)^(c*n))).trans hmass)
    rw [div_div,← pow_add,← Nat.add_mul]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (power_up (by unfold bound;omega) _)

omit [NeZero p] in
theorem nat_stage (a : ℕ) : ∃ c : ℕ, ∀ {n p : ℕ} [NeZero p], 2 ≤ n → Nat.Prime p →
    ∀ (A : Finset (ZMod p)) (q : ZMod p → ℕ),
      (p:ℝ)/2^(a*n) ≤ len A →
      len (graph A (fun x => (q x:ℤ)) + graph A (fun x => (q x:ℤ))) ≤ 2^(a*n)*len A →
      Wide c n A q := by
  obtain ⟨c,hc⟩ := exists_patch a
  refine ⟨cost (bound a c),?_⟩
  intro n p _ hn hp A q ha hd
  obtain ⟨Q,hQ,e,f,hx,hy,hadd⟩ := plane q
  have hf : Function.Injective f := Function.LeftInverse.injective
    (g := fun x : Plane Q => ZMod.castHom e (ZMod p) x.1) hx
  have hδ : len (A.image f + A.image f) ≤ 2^(a*n)*len A := by
    apply le_trans _ hd
    apply sum_images
    intro x _ y _ z _ w _ h
    apply hadd x y z w (congrArg Prod.fst h)
    have h' : (q x:ℤ)+q y = q z+q w := congrArg Prod.snd h
    exact_mod_cast h'
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hA := card_pos.mp (Nat.cast_pos.mp
    ((div_pos hp' (by positivity : 0 < (2:ℝ)^(a*n))).trans_le ha))
  obtain ⟨P⟩ := hc hn (A.image f) (hA.image _) (by
    simpa only [len,card_image_of_injective _ hf] using hδ)
  exact wide_of_patch hp hn A q ha e f hx hy P hδ

end GraphLift
end Cyclic.Orders.NearFour
end
