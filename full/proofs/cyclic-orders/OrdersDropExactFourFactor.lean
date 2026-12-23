import OrdersDropExactFourKernel

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset U3Network Denom.Exact
open Cube (len pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
namespace Kernel
open Module
open U3.Short (Inside box box_finite asMem asMem_val K mem_K)
variable {ι : Type} [Fintype ι] {R : ℝ} {p m r n d : ℕ} {a : ι} {L : Submodule ℤ (ι → ℤ)}


variable (w : ZMod p → ι → ℤ) (hw : ∀ s, w s ∈ L)
  (hs : ∀ s, Inside R (w s)) (ha : ∀ s, (w s a:ZMod p) = s)

omit [Fintype ι] in
include hw hs ha in
lemma factor [NeZero p] (_hR : 0 < R)
    (f : generated p a L R →ₗ[ℤ] (Fin r → ℤ)) (W : Fin r → ℕ)
    (hf : ∀ x : generated p a L R, Inside (3*R) x.val → ∀ i, (f x i).natAbs ≤ W i) :
    ∃ v : Fin r → ZMod p, ∀ x ∈ L, Inside R x →
      ∃ y : generated p a L R, y.val = (p:ℤ) • x ∧ (∀ i, (f y i).natAbs ≤ p*W i) ∧
        ∀ i, (f y i:ZMod p) = v i * (x a:ZMod p) := by
  let N := generated p a L R
  let u := fun x : ι → ℤ => asMem N ((p:ℤ) • x)
  have hu (x) (hx : x ∈ L) (hs' : Inside R x) :
      (u x).val = (p:ℤ) • x ∧ ∀ i, (f (u x) i).natAbs ≤ p*W i := by
    obtain ⟨y,hy,hf⟩ := telescope w hw hs ha f W hf x hx hs'
    have he : (u x).val = (p:ℤ) • x := asMem_val (hy ▸ y.property)
    exact ⟨he,by rw [show u x = y from Subtype.ext (he.trans hy.symm)];exact hf⟩
  let g := fun i x => (f (u x) i:ZMod p)
  have hsum (x y z) (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L)
      (h₁ : Inside R x) (h₂ : Inside R y) (h₃ : Inside R z)
      (he : (x a:ZMod p) + y a = z a) (i : Fin r) :
      g i x + g i y = g i z := by
    let b : N := ⟨x+y-z,(carry hx hy hz h₁ h₂ h₃ he).1⟩
    have he' : u x + u y - u z = (p:ℤ) • b := by
      apply Subtype.ext
      simp only [Submodule.coe_sub,Submodule.coe_add,(hu x hx h₁).1,(hu y hy h₂).1,
        (hu z hz h₃).1,Submodule.coe_smul_of_tower,b,smul_sub,smul_add]
    have he'' := congrArg (fun v : N => (f v i:ZMod p)) he'
    simp only [map_sub,map_add,map_smul,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul] at he''
    exact sub_eq_zero.mp he''
  let φ (i : Fin r) : ZMod p →+ ZMod p :=
    AddMonoidHom.mk' (fun s => g i (w s)) (fun x y =>
      (hsum _ _ _ (hw x) (hw y) (hw (x+y)) (hs _) (hs _) (hs _) (by rw [ha,ha,ha]) i).symm)
  refine ⟨fun i => φ i 1,fun x hx hx' => ⟨u x,(hu x hx hx').1,(hu x hx hx').2,fun i => ?_⟩⟩
  let s : ZMod p := x a
  have he : g i x + g i (w 0) = g i (w s) :=
    hsum x _ _ hx (hw _) (hw _) hx' (hs _) (hs _) (by rw [ha,ha,add_zero]) i
  change g i x + φ i 0 = φ i s at he
  rw [map_zero,add_zero] at he
  refine he.trans ?_
  change φ i s = φ i 1 * s
  have h := map_nsmul (φ i) s.val (1 : ZMod p)
  rw [nsmul_eq_mul,nsmul_eq_mul,ZMod.natCast_zmod_val,mul_one,mul_comm s] at h
  exact h

variable [Fact (Nat.Prime p)]

omit [Fintype ι] in
lemma rawCoordinates (D : ZMod p → Prop) (hd : eps n ≤ pr D) (hp : 2^(n+1) ≤ p)
    (u : ZMod p → ι → ℤ) (ha : ∀ x, D x → (u x a : ZMod p) = x)
    (hl : ∀ x, D x → ∀ y, D y → u x-u y ∈ L)
    (hu : ∀ x, D x → ∀ y, D y → Inside R (u x-u y)) (hR : 0 < R)
    (j : ι) (o : ZMod p) (ho : D o)
    (f : generated p a L ((2:ℝ)^(n+1)*R) →ₗ[ℤ] (Fin r → ℤ)) (W : Fin r → ℕ)
    (hf : ∀ x : generated p a L ((2:ℝ)^(n+1)*R),
      Inside (3*((2:ℝ)^(n+1)*R)) x.val → ∀ i, (f x i).natAbs ≤ W i)
    (α : Fin r → ℝ) (hα : ∀ x, (x.val j:ℝ) = ev α (f x)) :
    ∃ (z : ZMod p → Fin r → ℤ) (b v : Fin r → ZMod p) (c : ℝ),
      (∀ x, D x → ∀ i, (z x i).natAbs ≤ p*W i) ∧
      (∀ x, D x → ∀ i, (z x i:ZMod p) = b i + v i*x) ∧
      ∀ x, D x → (u x j:ℝ) = (c + ∑ i, α i * (z x i:ℝ))/p := by
  choose w hw hs ht using sections D hd hp u ha hl hu
  obtain ⟨v,hv⟩ := factor w hw hs ht (by positivity) f W hf
  have hy (x) (hx : D x) := hv _ (hl x hx o ho) (fun i => (hu x hx o ho i).trans
    (le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num))))
  choose! y he hb hy' using hy
  refine ⟨fun x => f (y x),fun i => -(v i*o),v,p*(u o j:ℝ),hb,
    fun x hx i => ?_,fun x hx => ?_⟩
  · rw [hy' x hx,Pi.sub_apply,Int.cast_sub,ha x hx,ha o ho]; ring
  · have hh := hα (y x)
    rw [he x hx,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Int.cast_mul,Int.cast_natCast,Int.cast_sub] at hh
    simp only [ev,←Int.cast_smul_eq_zsmul ℝ,smul_eq_mul,mul_comm (↑(f (y x) _) : ℝ)] at hh
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (NeZero.ne p))]
    linarith

end Kernel
end Cyclic.Orders.NearFour.Exact
end
