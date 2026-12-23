import OrdersDropExactFourThin
import OrdersDropExactFourRead
import OrdersOrderedNearFourPlane

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset U3Network Denom.Exact
open Cube (len pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
namespace Flat
open Module U3.Lifts
open U3.Short (box K)
variable {p Q a k h c n d : ℕ} [NeZero Q] [Fact (Nat.Prime p)]
  {A : Finset (Plane Q)} {P : Fin d → ZMod Q}

def lattice (Ω : Finset (Plane Q)) (o : Plane Q) (D : Finset (Plane Q)) :=
  vectorSpan ℤ (↑(D.image (lift Ω o)) : Set (V Ω))

lemma valid_lattice (Ω : Finset (Plane Q)) (o : Plane Q) (D : Finset (Plane Q)) :
    lattice Ω o D ≤ valid Ω := by
  rw [lattice,vectorSpan,Submodule.span_le,Set.vsub_subset_iff]
  intro x hx y hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp hx
  obtain ⟨y,_,rfl⟩ := mem_image.mp hy
  exact lift_sub_valid _ _ _

lemma kernel_count (B : Band a k h n A P) (hn : 2 ≤ n) (e : p ∣ Q) (o : Plane Q)
    (D : Finset (Plane Q)) (hs : D ⊆ B.S) (ha : A.Nonempty)
    (hm : len A/2^(c*n) ≤ len D)
    (hi : Set.InjOn (fun x : Plane Q => ZMod.castHom e (ZMod p) x.1) (D : Set (Plane Q))) :
    (box (K p (.inl false) (lattice B.Ω o D)) ((Q:ℝ)/32)).ncard ≤ 2^((h+c+2)*n*(n+d)) := by
  let ρ := ZMod.castHom e (ZMod p)
  let L := lattice B.Ω o D
  have hA := Cube.len_pos ha
  have hp : 0 < (Q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.cast_pos.mp
    ((div_pos hA (by positivity : 0 < (2:ℝ)^(c*n))).trans_le hm))
  let T := D.image (fun x => x-y)
  have ht : len T = len D := by
    unfold T len
    rw [card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)]
  have htrans := translate_count (L := K p (.inl false) L) (Ω:=B.Ω)
    (fun _ hu => valid_lattice _ _ _ hu.1) T (by
      intro θ hθ z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact B.arc θ hθ x (hs hx) y (hs hy)) (by
      intro u hu v hv x hx z hz he
      obtain ⟨x,hx₁,rfl⟩ := mem_image.mp hx
      obtain ⟨z,hz₁,rfl⟩ := mem_image.mp hz
      have he' := congrArg (fun z : Plane Q => ρ z.1) he
      have hu' : ρ (base u).1 = 0 := by rw [base,map_intCast]; exact hu.2
      have hv' : ρ (base v).1 = 0 := by rw [base,map_intCast]; exact hv.2
      simp only [Prod.fst_add,Prod.fst_sub,map_add,map_sub,hu',hv',zero_add,sub_left_inj] at he'
      exact congrArg (fun w => w-y) (hi hx₁ hz₁ he'))
  rw [ht] at htrans
  have hh := count_loss (sq_pos_of_pos hp) (by positivity)
    (mul_nonneg (Nat.cast_nonneg _) (Cube.len_nonneg _)) B.large htrans
  let z : ℝ := (box (K p (.inl false) L) ((Q:ℝ)/32)).ncard
  have hz : 0 ≤ z := Nat.cast_nonneg _
  have hz' := (mul_le_mul_of_nonneg_left hm hz).trans hh
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hz'
  have h1 : z ≤ 4*((2:ℝ)^(h*n*(n+d))*2^(c*n)) := by
    apply le_of_mul_le_mul_right _ hA
    exact hz'.trans_eq (by ring)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_ofNat]
  apply h1.trans
  rw [←pow_add]
  apply four_bound
  have h2 : 1 ≤ n+d := by omega
  have h3 : 1 ≤ n*(n+d) := Nat.mul_pos (by omega) h2
  linarith only [Nat.le_mul_of_pos_right (c*n) h2,h3]

def patchCost (a k h : ℕ) := a+(h+100*(a+k+10)+2)

lemma patch (B : Band a k h n A P) (ha : A.Nonempty) (hc : Cover (a*n) A P)
    (hn : 2 ≤ n) (hd : d ≤ a*n^2)
    (D : ZMod p → Prop) (g : ZMod p → Plane Q) (e : p ∣ Q)
    (hg : ∀ x, ZMod.castHom e (ZMod p) (g x).1 = x)
    (hA : A = (univ.filter D).image g) (hm : (p:ℝ)/2^(a*n) ≤ len A) :
    let C := Kernel.readCost a (patchCost a k h)
    Coordinates (C*n) (C*(n+d)) D (fun x => (g x).2.val) := by
  have hin : Function.Injective g := Function.LeftInverse.injective
    (g := fun x : Plane Q => ZMod.castHom e (ZMod p) x.1) hg
  have hi : Set.InjOn Prod.fst (A : Set (Plane Q)) := by
    rw [hA]
    intro x hx y hy hxy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    exact congrArg g ((hg x).symm.trans ((congrArg (ZMod.castHom e (ZMod p)) hxy).trans (hg y)))
  obtain ⟨T,o,ht,hm',hs,hr⟩ := thin B ha hc hi hn
  let U := (univ.filter D).filter (fun x => g x ∈ T)
  obtain ⟨_,hu⟩ := len_pull (univ.filter D) g hin (show T ⊆ _ by rw [←hA]; exact ht.trans B.sub)
  have hmem (x) (hx : x ∈ U) : g x ∈ T := (mem_filter.mp hx).2
  let L := lattice B.Ω o T
  let u := fun x => lift B.Ω o (g x)
  let c := patchCost a k h
  have hU : eps (c*n) ≤ pr (fun x => x ∈ U) := by
    apply GraphLift.len_pr.mpr
    rw [show len U = len T from hu]
    refine le_trans ?_ ((div_le_div_of_nonneg_right hm (by positivity)).trans hm')
    rw [div_div,← pow_add,← Nat.add_mul]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (power_up (by unfold c patchCost;omega) _)
  have hK := kernel_count B hn e o T ht ha hm' (by
    intro x hx y hy hxy
    obtain ⟨a,_,rfl⟩ := mem_image.mp (hA ▸ (ht.trans B.sub) hx : x ∈ (univ.filter D).image g)
    obtain ⟨b,_,rfl⟩ := mem_image.mp (hA ▸ (ht.trans B.sub) hy : y ∈ (univ.filter D).image g)
    simp only [hg] at hxy
    rw [hxy])
  have ha' (x) (_ : x ∈ U) : (u x (.inl false):ZMod p) = x := by
    have he := congrArg (ZMod.castHom e (ZMod p)) (ZMod.natCast_zmod_val (g x).1)
    change (((g x).1.val:ℤ):ZMod p) = x
    rw [Int.cast_natCast,← map_natCast (ZMod.castHom e (ZMod p))]
    exact he.trans (hg x)
  have hl (x) (hx : x ∈ U) (y) (hy : y ∈ U) : u x-u y ∈ L := by
    have h := vsub_mem_vectorSpan ℤ (s:=(↑(T.image (lift B.Ω o)) : Set (V B.Ω)))
      (mem_image_of_mem (lift B.Ω o) (hmem x hx)) (mem_image_of_mem (lift B.Ω o) (hmem y hy))
    exact h
  have hz := Kernel.coordinates hn hd _ hU u ha' hl
    (R:=(Q:ℝ)/32) (fun x hx y hy i => by
      simpa only [u,Pi.sub_apply,Int.cast_sub] using hs _ (hmem x hx) _ (hmem y hy) i)
    (by have := NeZero.pos Q; positivity)
    (hr.trans (Nat.mul_le_mul_right _ (by unfold c patchCost; omega)))
    (hK.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (by unfold c patchCost;omega))))) (.inl true)
  obtain ⟨S,hsub,hpop,r,hr',v,α,C,m,hb,he⟩ := hz
  exact ⟨S,fun x hx => (mem_filter.mp (mem_filter.mp (hsub x hx)).1).2,hpop,r,hr',v,α,C,m,hb,
    fun x hx => by simpa only [u,lift,Int.cast_natCast] using he x hx⟩

#print axioms patch
end Flat
end Cyclic.Orders.NearFour.Exact
end
