import OrdersGowersSliceDefs

/-! A unit affine character cancels on any face of dimension at least
two. In particular the signed product on such a face is periodic in
its base, even if no individual vertex function is periodic. -/
noncomputable section
namespace Cyclic.Orders.Nil.Slice
open Sharp MeasureTheory Filter Finset
open scoped Classical BigOperators ComplexConjugate ENNReal
set_option autoImplicit false
variable {r a k : ℕ} {M : Twist.IMat r} {B : Vec r → Vec r → ℝ}
  {θ : Z r → ℂ} {F : Vertex a → Vec r → ℂ} {f : Vec r → ℂ}


lemma peel_factor (S : Vertex a) {i : Fin a} (hi : i ∉ S) (f : Vertex a → ℂ) :
    (∏ w ∈ (insert i S).powerset, Gowers.twist w.card (f w)) =
      ∏ w ∈ S.powerset, Gowers.twist w.card (f w * conj (f (insert i w))) := by
  rw [prod_powerset_insert hi,← prod_mul_distrib]
  apply prod_congr rfl
  intro w hw
  have hie : i ∉ w := fun hm => hi (mem_powerset.mp hw hm)
  rw [card_insert_of_notMem hie,Gowers.twist_succ,Gowers.twist_mul,Gowers.twist_conj]

lemma constant_cancel (S : Vertex a) (hs : 1 ≤ S.card) (z : ℂ) (hz : ‖z‖ = 1) :
    (∏ w ∈ S.powerset, Gowers.twist w.card z) = 1 := by
  obtain ⟨i,hi⟩ := card_pos.mp hs
  have he := peel_factor (S.erase i) (notMem_erase i _) (fun _ => z)
  rw [insert_erase hi] at he
  rw [he]
  simp only [Complex.mul_conj',hz,Complex.ofReal_one,one_pow,Gowers.twist_one,prod_const_one]

lemma affine_cancel_on (S : Vertex a) (hs : 2 ≤ S.card)
    (L : Vec r → ℝ) (hL : ∀ x y, L (x+y) = L x + L y)
    (h : Fin a → Vec r) (x : Vec r) {c : ℂ} (hc : ‖c‖ = 1) :
    (∏ w ∈ S.powerset, Gowers.twist w.card (c * Gowers.e (L (Gowers.vertex h x w)))) = 1 := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
  have he := peel_factor (S.erase i) (notMem_erase i _)
    (fun w => c * Gowers.e (L (Gowers.vertex h x w)))
  rw [insert_erase hi] at he
  refine he.trans (Eq.trans ?_ (constant_cancel (S.erase i)
    (by rw [card_erase_of_mem hi]; omega) (conj (Gowers.e (L (h i)))) (by simp)))
  apply prod_congr rfl
  intro w hw
  have hw' : i ∉ w := fun hi' => notMem_erase i S (mem_powerset.mp hw hi')
  have he' : Gowers.vertex h x (insert i w) = Gowers.vertex h x w + h i := by
    rw [Gowers.vertex_insert _ _ hw',Gowers.vertex,Gowers.vertex]
    abel
  rw [he',hL,Twist.phase_add,← mul_assoc]
  have hunit : ‖c * Gowers.e (L (Gowers.vertex h x w))‖ = 1 := by simp [hc]
  rw [map_mul,← mul_assoc,Complex.mul_conj',hunit,Complex.ofReal_one,one_pow,one_mul]

theorem linear_cancel (ha : 2 ≤ a) (L : Vec r → ℝ) (hL : ∀ x y, L (x+y) = L x + L y)
    (h : Fin a → Vec r) (x : Vec r) :
    (∏ w, Gowers.twist w.card (Gowers.e (L (affine x h w)))) = 1 := by
  simpa only [powerset_univ,one_mul,affine,Gowers.vertex] using
    (affine_cancel_on univ (by simpa) L hL h x (c := 1) (by simp))

lemma face_periodic (ha : 3 ≤ a) (hF : ∀ w, Twist.Conditions M B θ (F w))
    (i : Fin a) (h : Fin a → Vec r) : Twist.Periodic (Gowers.face i F h) := by
  intro x n
  have he (w : Vertex a) : Gowers.vertex h (x + Twist.castZ n) w =
      Gowers.vertex h x w + Twist.castZ n := by unfold Gowers.vertex; abel
  have hs : 2 ≤ ((univ : Vertex a).erase i).card := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    omega
  have hp := affine_cancel_on _ hs (fun u => B u (Twist.castZ n))
    (fun u v => (hF ∅).add_left u v _) h x ((hF ∅).norm_phase n)
  simp only [Gowers.face,he,fun w => (hF w).shift _ n]
  simp only [Gowers.twist_mul,prod_mul_distrib] at hp ⊢
  rw [hp,one_mul]

#print axioms linear_cancel
#print axioms face_periodic

end Cyclic.Orders.Nil.Slice
end
