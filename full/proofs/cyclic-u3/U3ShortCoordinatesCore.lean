import U3Short
import U3ShortCoordinateDefs

/-! The readout, width cost and horizontal kernel used for the two
coordinate constructions. The original integer sum determines the sum
of the new coordinates. -/

noncomputable section
namespace Cyclic.U3.Short
open Finset Module
open Cube (len)
open Predict (graph)
open scoped Classical Pointwise
set_option autoImplicit false

variable {ι : Type} {p n c r : ℕ}

theorem cost_ge (c : ℕ) : c ≤ cost c := Nat.le_add_left _ _

theorem cost_width (hr : r ≤ c*n) {m : ℕ} (hm : m ≤ 2^(c*n^2)) :
    2^(8*r^2) * m ≤ 2^(cost c*n^2) := by
  refine (Nat.mul_le_mul_left _ hm).trans ?_
  rw [← pow_add, cost, add_mul, mul_assoc 8, ← mul_pow]
  exact Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 2)) _)

theorem cost_two (c n : ℕ) : (2:ℝ)^(c*n) ≤ 2^(cost c*n) :=
  pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (cost_ge c))

def asMem (L : Submodule ℤ (ι → ℤ)) (w : ι → ℤ) : L :=
  if h : w ∈ L then ⟨w,h⟩ else 0

theorem asMem_val {L : Submodule ℤ (ι → ℤ)} {w : ι → ℤ} (h : w ∈ L) :
    (asMem L w).val = w := by simp [asMem,h]

theorem read_axis {L : Submodule ℤ (ι → ℤ)} (b : Basis (Fin r) ℤ L) (x : L) (i : ι) :
    ∑ j, b.repr x j * (b j).val i = x.val i := by
  have h := congrArg (fun v : L => v.val i) (b.sum_repr x)
  simpa only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,
    Pi.smul_apply,smul_eq_mul] using h

theorem K_rank [Fintype ι] (p : ℕ) (a : ι) (L : Submodule ℤ (ι → ℤ)) :
    finrank ℤ (K p a L) ≤ finrank ℤ L :=
  Submodule.finrank_mono (fun _ h => (mem_K.mp h).1)

def scale (p : ℕ) (a : ι) (L : Submodule ℤ (ι → ℤ)) : L →ₗ[ℤ] K p a L where
  toFun x := ⟨(p:ℤ) • x.val, mem_K.mpr ⟨L.smul_mem _ x.property, by
    rw [Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,zero_mul]⟩⟩
  map_add' x y := Subtype.ext (smul_add _ x.val y.val)
  map_smul' m x := Subtype.ext (smul_comm (p:ℤ) m x.val)

theorem scale_val (p : ℕ) (a : ι) (L : Submodule ℤ (ι → ℤ)) (x : L) (i : ι) :
    (scale p a L x).val i = (p:ℤ) * x.val i := rfl

variable [NeZero p] {L : Submodule ℤ (ι → ℤ)} {a : ι}

/-- Any linear observable of the scaled lift, reduced modulo p, factors
through the horizontal coordinate. This also covers a trivial image. -/
theorem horizontal_factor (hp : Nat.Prime p) (f : K p a L →ₗ[ℤ] ℤ) :
    ∃ v : ZMod p, ∀ x : L, (f (scale p a L x) : ZMod p) = v * (x.val a : ZMod p) := by
  let g : L →+ ZMod p := (Int.castRingHom (ZMod p)).toAddMonoidHom.comp
    (f.comp (scale p a L)).toAddMonoidHom
  let h : L →+ ZMod p := (Int.castRingHom (ZMod p)).toAddMonoidHom.comp
    ((LinearMap.proj a : (ι → ℤ) →ₗ[ℤ] ℤ).comp L.subtype).toAddMonoidHom
  have hv (x : L) (hx : h x = 0) : g x = 0 := by
    let w : K p a L := ⟨x.val,mem_K.mpr ⟨x.property,hx⟩⟩
    change (f (scale p a L x) : ZMod p) = 0
    rw [show scale p a L x = (p:ℤ) • w from rfl, map_smul,smul_eq_mul,Int.cast_mul,
      Int.cast_natCast, ZMod.natCast_self,zero_mul]
  change ∃ v : ZMod p, ∀ x : L, g x = v * h x
  by_cases h0 : ∀ x, h x = 0
  · exact ⟨0,fun x => by rw [zero_mul]; exact hv x (h0 x)⟩
  push Not at h0
  obtain ⟨y,hy⟩ := h0
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨g y / h y,fun x => ?_⟩
  have hz : h ((h y).val • x - (h x).val • y) = 0 := by
    rw [map_sub,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,
      ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,mul_comm,sub_self]
  have he := hv _ hz
  rw [map_sub,map_nsmul,map_nsmul,nsmul_eq_mul,nsmul_eq_mul,
    ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,sub_eq_zero] at he
  rw [div_mul_eq_mul_div,eq_div_iff hy]
  exact (mul_comm _ _).trans (he.trans (mul_comm _ _))

omit [NeZero p] in
theorem graph_transport [Fintype ι] {r : ℕ} (D : Finset (ZMod p)) (u : ZMod p → ι → ℤ)
    (b : Basis (Fin r) ℤ (K p a L)) (x₀ : ZMod p) (h₀ : x₀ ∈ D)
    (hL : ∀ x ∈ D, ∀ y ∈ D, u x - u y ∈ L) :
    let z := fun x i => b.repr (scale p a L (asMem L (u x - u x₀))) i
    len (graph D z + graph D z) ≤ len (graph D u + graph D u) := by
  intro z
  let F := fun t : ι → ℤ => b.equivFun (scale p a L (asMem L t))
  let Φ := fun w : ZMod p × (ι → ℤ) => (w.1, F (w.2 - u x₀ - u x₀))
  apply Nat.cast_le.mpr
  apply card_le_card_of_surjOn Φ
  intro w hw
  obtain ⟨s,hs,t,ht,rfl⟩ := mem_add.mp hw
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hs
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
  have hx' := hL x hx x₀ h₀
  have hy' := hL y hy x₀ h₀
  refine ⟨(x,u x)+(y,u y),add_mem_add (mem_image_of_mem (fun t => (t,u t)) hx)
    (mem_image_of_mem (fun t => (t,u t)) hy),Prod.ext rfl ?_⟩
  have he : asMem L (u x+u y-u x₀-u x₀) = asMem L (u x-u x₀) + asMem L (u y-u x₀) := by
    apply Subtype.ext
    rw [show u x+u y-u x₀-u x₀ = (u x-u x₀)+(u y-u x₀) by abel,
      asMem_val (L.add_mem hx' hy'),Submodule.coe_add,asMem_val hx',asMem_val hy']
  change b.equivFun (scale p a L (asMem L (u x+u y-u x₀-u x₀))) = z x + z y
  rw [he,map_add,map_add]
  rfl

#print axioms horizontal_factor
#print axioms graph_transport
end Cyclic.U3.Short
end
