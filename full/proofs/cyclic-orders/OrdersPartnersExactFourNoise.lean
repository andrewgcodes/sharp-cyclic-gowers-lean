import OrdersPartnersExactFourPhase

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Fresh U3Network
open scoped Pointwise

/-- Reversing all raw coefficient intervals negates the image point,
even when the generators have relations. -/
theorem Fresh.paint_symmetric {d : ℕ} {G : Type} [Fintype G] [AddCommGroup G]
    (P : Fin d → G) (R : ℕ) : (paint P R).opp = paint P R := by
  let rev := fun z : Raw d R => fun i => Fin.rev (z i)
  have hi : Function.Involutive rev := by
    intro z
    funext i
    exact Fin.rev_rev _
  have he (z : Raw d R) : intVec (rev z) = -intVec z := by
    funext i
    have := (z i).isLt
    simp only [rev,intVec,Fin.val_rev,Pi.neg_apply]
    omega
  apply Law.avg_ext
  intro f
  rw [Law.avg_opp,paint,Law.avg_map,Law.avg_map,Law.avg,Law.avg]
  apply Fintype.sum_equiv hi.toPerm
  intro z
  change _ = _ * f (Denom.Exact.ev P (intVec (rev z)))
  rw [he]
  simp only [Law.unif,Denom.Exact.ev,Pi.neg_apply,neg_smul,sum_neg_distrib]

theorem noise_data {a n d p : ℕ} [NeZero p] (ha : 1 ≤ a) (hn : 2 ≤ n) (hd : d ≤ a*n^2)
    (A : Finset (Plane p)) (P : Fin d → ZMod p)
    (hs : A.Nonempty) (hg : Set.InjOn Prod.fst (A : Set (Plane p))) (h : Cover (a*n) A P) :
    Noise a (Fresh.rate a) n d A P (paint (vertical P) (width a n d)) := by
  have hZ := paint_small (vertical P) (width a n d)
  refine ⟨one ha hn hd _,grow _ _,?_,?_,?_,?_,phase a n P⟩
  · intro X Y hx hy
    apply cover_entropy hn hs h.1
    intro t ht
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := (Law.map_support _ _ _).mp ht
    rw [Law.prod_mass] at hxy
    exact add_mem_add (hx _ (pos_of_mul_pos_left hxy (Y.nn _)))
      (hy _ (pos_of_mul_pos_right hxy (X.nn _)))
  · intro X Y hx hy
    exact cover_entropy hn hs h.2 (on_dif hx hy)
  · intro X hx
    exact separated hg hx hZ
  intro X hx
  exact separated hg hx (conv_supported hZ (opp_supported hZ))

theorem noise : Noises := by
  intro a ha
  refine ⟨Fresh.rate a,by unfold Fresh.rate;omega,?_⟩
  intro n hn p _ d hd A P hs hg h
  exact ⟨_,noise_data ha hn hd A P hs hg h⟩

#print axioms Fresh.paint_symmetric
#print axioms noise_data
#print axioms noise

end Cyclic.Orders.NearFour.Exact
end
