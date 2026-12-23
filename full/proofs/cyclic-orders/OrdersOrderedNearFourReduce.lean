import OrdersOrderedNearFourTurns
import OrdersOrderedNearFourPull

noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open Finset
open Cube (len pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n a c r s d : ℕ} {V G : Type}

namespace Torsion
open U3.Predict
open U3Network (loss)
open scoped Pointwise

def bill (a c : ℕ) := a + loss a + 2*c + 2

theorem reduce (a : ℕ) : ∃ k : ℕ, 1 ≤ k ∧ ∀ n : ℕ, 2 ≤ n →
    ∀ {p : ℕ} [NeZero p] {G V : Type} [AddCommGroup G] [AddCommGroup V]
      (π : V →+ G), Function.Surjective π →
    ∀ (D : Finset (ZMod p)) (q : ZMod p → G),
      (p:ℝ) / 2^(a*n) ≤ len D →
      len (graph D q + graph D q) ≤ 2^(a*n)*len D →
      ∃ (S : Finset (ZMod p)) (u : ℕ) (o : ZMod p) (f : ZMod p → V),
        S ⊆ D ∧ (p:ℝ) / 2^(k*n) ≤ len S ∧ 1 ≤ u ∧ u ≤ 2^(k*n) ∧
        (∀ x ∈ S, π (f x) = u • (q x-q o)) ∧
        len (graph S f + graph S f) ≤ 2^(k*n)*len S := by
  obtain ⟨c,hc,hcut⟩ := torsion_cut (specCost a)
  refine ⟨bill a c,by unfold bill;omega,?_⟩
  intro n hn p _ G V _ _ π hπ D q hd hg
  obtain ⟨F,K,hF,hF',hK,hK',X,Y,M,hM,he⟩ := components q
  let f := fun x => (x,Y x)
  let A := graph D Y
  have h₀ : len A = len D := U3.Lifts.graph_size _ _
  have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hA : A.Nonempty := card_pos.mp (Nat.cast_pos.mp
    (((div_pos hp (by positivity : 0 < (2:ℝ)^(a*n))).trans_le hd).trans_eq h₀.symm))
  have hA' : len (A+A) ≤ 2^(a*n)*len D := by
    apply le_trans _ hg
    apply U3.Lifts.sum_images
    intro x _ y _ z _ w _ e
    exact Prod.ext (show x+y=z+w from congrArg Prod.fst e)
      (he x y z w (congrArg Prod.snd e)).2
  let ρ := AddMonoidHom.fst (ZMod p) K
  have hi : Set.InjOn ρ (A : Set _) := by
    intro x hx y hy e
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    change i = j at e
    rw [e]
  obtain ⟨T,hT,hsize,Ω,hΩ,hphase⟩ :=
    spectrum_patch ρ (a := a) hn A hA (by
      rw [h₀]
      exact U3Network.sumBound hA') hi
  have ht : T.Nonempty := card_pos.mp (Nat.cast_pos.mp
    ((div_pos (Cube.len_pos hA) (by positivity : 0 < (2:ℝ)^(loss a*n))).trans_le hsize))
  obtain ⟨d,u,χ,hd',hu,hub,hχ⟩ := hcut n hn (vertical ρ Ω) hΩ
  obtain ⟨z,hz⟩ := ht
  obtain ⟨o,_,h₁⟩ := mem_image.mp (hT hz)
  obtain ⟨U,hU,hcount,Z,hz',hZ⟩ := turn_patch ρ T Ω (f o)
    (by rw [show f o = z from h₁]; exact hz) hphase χ hχ
  let S := D.filter fun x => f x ∈ U
  obtain ⟨_,hS⟩ := U3.Lifts.len_pull D f (fun _ _ e => congrArg Prod.fst e) (hU.trans hT)
  have hsub : S ⊆ D := filter_subset _ _
  have hmem (x) (h : x ∈ S) : f x ∈ U := (mem_filter.mp h).2
  obtain ⟨v,hv,hv'⟩ := pull_model π hπ q X Y M hM he S o u Z
    (fun x hx y hy z hz w hw => hz' _ (hmem x hx) _ (hmem y hy) _ (hmem z hz) _ (hmem w hw))
    (fun w => hZ (fun i : S => f i.val) w)
  have hnum : (2:ℝ)^(a*n) * len D ≤ 2^(bill a c*n) * len S := by
    rw [show len S = len U from hS]
    rw [h₀] at hsize
    have ht' := (div_le_iff₀' (by positivity)).mp hsize
    apply (mul_le_mul_of_nonneg_left (ht'.trans
      (mul_le_mul_of_nonneg_left hcount (by positivity))) (by positivity :
        0 ≤ (2:ℝ)^(a*n))).trans
    rw [← mul_assoc,← mul_assoc,show (4:ℝ) = 2^2 by norm_num,← pow_mul,← pow_add,← pow_add]
    apply mul_le_mul_of_nonneg_right _ (Cube.len_nonneg _)
    apply pow_le_pow_right₀ (by norm_num)
    unfold bill
    simp only [add_mul,mul_assoc]
    omega
  refine ⟨S,u,o,v,hsub,(div_le_iff₀' (by positivity)).mpr
    (((div_le_iff₀' (by positivity)).mp hd).trans hnum),hu,hub.trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by unfold bill;omega))),
    hv,hv'.trans ((Cube.len_mono ?_).trans (hg.trans hnum))⟩
  exact add_subset_add (image_mono _ hsub) (image_mono _ hsub)

end Torsion
end Cyclic.Orders.NearFour
end
