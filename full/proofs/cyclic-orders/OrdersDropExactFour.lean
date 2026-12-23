import OrdersDropExactFourPatch
import OrdersDropExactFourCovers
import OrdersPartnersExactFourNoise

/-! Coordinate lemma for graphs in a cyclic plane or with an
unrestricted integer vertical coordinate, allowing independent vertical
box errors. All powers precede the prime and the actual columns. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset U3Network Denom.Exact
open Cube (len pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

variable {A p Q n d : ℕ}

def cost (a c : ℕ) :=
  Kernel.readCost a (Flat.patchCost a (Fresh.keep c) (Fresh.bits a c))

lemma cost_ge (a c : ℕ) : 1 ≤ cost a c := by
  unfold cost Kernel.readCost
  omega

lemma run (a : ℕ) (ha : 1 ≤ a) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p Q : ℕ} [Fact (Nat.Prime p)] [NeZero Q] {d : ℕ}, d ≤ a*n^2 →
    ∀ (D : ZMod p → Prop) (g : ZMod p → Plane Q) (e : p ∣ Q)
      (P : Fin d → ZMod Q), (∀ x, ZMod.castHom e (ZMod p) (g x).1 = x) →
      eps (a*n) ≤ pr D →
      (let G := (univ.filter D).image g
       Covered (a*n) (p*2^(a*n)) (G+G) P ∧ Covered (a*n) (p*2^(a*n)) (G-G) P) →
      Coordinates (C*n) (C*(n+d)) D (fun x => (g x).2.val) := by
  obtain ⟨b,_,h⟩ := noise (a+a) (by omega)
  refine ⟨cost (a+a) b,cost_ge _ _,?_⟩
  intro n hn p Q _ _ d hd D g e P hg hD hc
  let G := (univ.filter D).image g
  have hf : Function.Injective g := Function.LeftInverse.injective
    (g:=fun x : Plane Q => ZMod.castHom e (ZMod p) x.1) hg
  obtain ⟨hne,hc',hsize⟩ := adapt hf hD hc
  rw [← add_mul] at hc' hsize
  have hi : Set.InjOn Prod.fst (G : Set (Plane Q)) := by
    intro x hx y hy hxy
    obtain ⟨x,_,rfl⟩ := mem_image.mp hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hy
    exact congrArg g ((hg x).symm.trans ((congrArg (ZMod.castHom e (ZMod p)) hxy).trans (hg y)))
  have hd' := hd.trans (Nat.mul_le_mul_right _ (Nat.le_add_right a a))
  obtain ⟨Z,hz⟩ := h n hn hd' G P hne hi hc'
  obtain ⟨B⟩ := Fresh.band hne hn hd' hz
  exact Flat.patch B hne hc' hn hd' D g e hg rfl hsize

theorem graphCoordinates : GraphCoordinates := by
  intro a ha
  obtain ⟨C,hC,h⟩ := run a ha
  refine ⟨C,hC,?_⟩
  intro n hn p _ d hd D u P hD hc
  refine h n hn hd D (fun x => (x,u x)) dvd_rfl P (by intro x; simp) hD ?_
  have hh := hc.map (AddMonoidHom.id _) (AddMonoidHom.id _) 0
  simpa only [AddMonoidHom.id_apply,add_zero] using hh

theorem integerGraphCoordinates : IntegerGraphCoordinates := by
  intro a ha
  obtain ⟨C,hC,h⟩ := run a ha
  refine ⟨C,hC,?_⟩
  intro n hn p _ d hd D u P hD hc
  obtain ⟨Q,_,e,f,v,W,hf,hv,hw⟩ := integer_plane hc
  obtain ⟨S,hs,hpop,r,hr,w,β,c,m,hm,he⟩ := h n hn hd D f e W hf hD hw
  refine ⟨S,hs,hpop,r,hr,w,β,c+v,m,hm,fun x hx => ?_⟩
  have hl : ((f x).2.val:ℝ) = (u x:ℝ)-v := by exact_mod_cast hv x
  linarith only [he x hx,hl]

#print axioms graphCoordinates
#print axioms integerGraphCoordinates
end Cyclic.Orders.NearFour.Exact
end
