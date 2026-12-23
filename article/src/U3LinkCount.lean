import U3LinkLattice
import U3NetworkCount
import U3ShortCoordinateDefs

/-!
# Counting the short lattice vectors
In the graph case, include all translates by the selected inputs in
the same Fourier bound. Their horizontal coordinates are disjoint.
-/
noncomputable section
namespace Cyclic.U3.Lifts
open Finset U3Network
open Cube (len)
open scoped Classical Pointwise
set_option autoImplicit false
variable {p : ℕ} [NeZero p] {Ω : Finset (Plane p)}

lemma translate_short {T : Finset (Plane p)}
    (ht : ∀ θ ∈ Ω, ∀ x ∈ T, ‖chi θ x - 1‖ ≤ 1/32)
    {u : V Ω} (hu : u ∈ valid Ω) (hs : Short.Inside ((p:ℝ)/32) u)
    {x : Plane p} (hx : x ∈ T) (θ : Plane p) (hθ : θ ∈ Ω) :
    ‖chi θ (base u + x) - 1‖ ≤ 1/2 := by
  have hb := short_chord (θ := θ) (x := base u) (hu ⟨θ,hθ⟩) (hs _)
  rw [chi_add, show chi θ (base u) * chi θ x - 1 =
    (chi θ (base u) - 1) * chi θ x + (chi θ x - 1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_chi,mul_one]
  linarith only [hb,ht θ hθ x hx]

lemma translate_count {L : Submodule ℤ (V Ω)} (hv : L ≤ valid Ω)
    (T : Finset (Plane p)) (ht : ∀ θ ∈ Ω, ∀ x ∈ T, ‖chi θ x - 1‖ ≤ 1/32)
    (hi : ∀ u ∈ L, ∀ v ∈ L, ∀ x ∈ T, ∀ y ∈ T, base u + x = base v + y → x = y) :
    ((Short.box L ((p:ℝ)/32)).ncard:ℝ) * len T * len Ω ≤ 4*(p:ℝ)^2 := by
  let M := (Short.box_finite L ((p:ℝ)/32)).toFinset
  let g := fun w : V Ω × Plane p => base w.1 + w.2
  have hh (u) (hu : u ∈ M) : u ∈ L ∧ Short.Inside ((p:ℝ)/32) u :=
    ((Short.box_finite L ((p:ℝ)/32)).mem_toFinset).mp hu
  have inj : Set.InjOn g ↑(M ×ˢ T) := by
    rintro ⟨u,x⟩ h ⟨v,y⟩ k e
    obtain ⟨hu,hx⟩ := mem_product.mp h
    obtain ⟨hv',hy⟩ := mem_product.mp k
    obtain ⟨uL,su⟩ := hh _ hu
    obtain ⟨vL,sv⟩ := hh _ hv'
    have hxy := hi u uL v vL x hx y hy e
    subst y
    exact Prod.ext (valid_inj (hv uL) (hv vL) su sv (add_right_cancel e)) rfl
  have h := arc_count Ω ((M ×ˢ T).image g) (by
    intro θ hθ t ht'
    obtain ⟨⟨u,x⟩,hu,rfl⟩ := mem_image.mp ht'
    obtain ⟨hu,hx⟩ := mem_product.mp hu
    exact translate_short ht (hv (hh u hu).1) (hh u hu).2 hx _ hθ)
  have hcard : M.card = (Short.box L ((p:ℝ)/32)).ncard := by
    rw [← Set.ncard_coe_finset]
    exact congrArg Set.ncard (Set.Finite.coe_toFinset _)
  simpa only [len,card_image_of_injOn inj,card_product,Nat.cast_mul,hcard] using h

lemma count_general {L : Submodule ℤ (V Ω)} (hv : L ≤ valid Ω) :
    ((Short.box L ((p:ℝ)/32)).ncard:ℝ) * len Ω ≤ 4*(p:ℝ)^2 := by
  have ht : ∀ θ ∈ Ω, ∀ x ∈ ({0} : Finset (Plane p)), ‖chi θ x - 1‖ ≤ 1/32 := by
    simp
  simpa [len] using translate_count hv {0} ht (by simp)

lemma count_horizontal {L : Submodule ℤ (V Ω)} (hv : L ≤ valid Ω)
    {S : Finset (Plane p)} {o : Plane p} (ho : o ∈ S)
    (hf : Set.InjOn Prod.fst (S : Set (Plane p)))
    (hs : ∀ θ ∈ Ω, ∀ x ∈ S, ∀ y ∈ S, ‖chi θ (x-y) - 1‖ ≤ 1/32) :
    ((Short.box (Short.K p (.inl false) L) ((p:ℝ)/32)).ncard:ℝ) * len S * len Ω ≤
      4*(p:ℝ)^2 := by
  let T := S.image (fun x => x-o)
  have ht : len T = len S := by
    unfold T len
    rw [card_image_of_injective _ (fun _ _ e => sub_left_inj.mp e)]
  rw [← ht]
  refine translate_count (L := Short.K p (.inl false) L) (fun _ hu => hv hu.1) T ?_ ?_
  · intro θ hθ x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    exact hs θ hθ z hz o ho
  intro u hu v hv' x hx y hy e
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  have hh := congrArg Prod.fst e
  have eu : (base u).1 = 0 := hu.2
  have ev : (base v).1 = 0 := hv'.2
  simp only [Prod.fst_add,eu,ev,Prod.fst_sub,zero_add,sub_left_inj] at hh
  exact congrArg (fun w => w-o) (hf ha hb hh)

#print axioms count_general
#print axioms count_horizontal
end Cyclic.U3.Lifts
