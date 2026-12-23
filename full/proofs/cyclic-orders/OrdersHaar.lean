import OrdersControlHaarBase
import OrdersHaarBudget
import OrdersNetworkFlatSampling

/-! Haar compression for all positive filtration lengths.
The paired model and the simultaneous edge cut each use the
induction hypothesis once. The dimensions are added only after
pulling the final test back along the adjoint. -/
noncomputable section
namespace Cyclic.Orders.Nil
open Sharp (eps)
open Module
set_option autoImplicit false

theorem haar_step (k : ℕ) (hk : 2 ≤ k) (ih : HaarBound (k-1)) : HaarBound k := by
  obtain ⟨a,ha,H⟩ := ih
  obtain ⟨b,_,cut⟩ := cut_center k hk
  obtain ⟨c,_,flat⟩ := Flat.capture (k+1) (by omega)
  let p := 3*2*2^k
  let m := a*p*2^(k+1)
  let q := edgeCost k * (3*m)
  let r := 3*(3*m)
  obtain ⟨C,hC,hr,hcost⟩ := Cost.absorb a b c p q r
  refine ⟨C,hC,?_⟩
  intro n hn d G hs F hf he
  have hp : 2 ≤ p*n := by unfold p; exact hn.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hm : 2 ≤ m*n := hn.trans (Nat.le_mul_of_pos_left _ (by unfold m p; positivity))
  have hq : 2 ≤ q*n := by
    have := edgeCost_pos k
    exact hn.trans (Nat.le_mul_of_pos_left _ (by unfold q m p; positivity))
  have h1 : HaarAt (k-1) (p*n) (a*(p*n)^a) (eps (a*(p*n))) := H hp
  rw [show p*n = 3*n*2*2^k by unfold p; ring] at h1
  obtain ⟨f,hf',ht,hf0,back⟩ := Model.purify (G := G) (by omega) F hf hn (by rw [hs]; exact he)
  rw [hs] at hf0
  obtain ⟨e,Q,hsQ,hQ,g,hg,hg0,back'⟩ :=
    Pair.reduce (by omega) hs h1 (eps_pos _) f hf' ht hf0
  rw [show 3*n*2*2^k = p*n by unfold p; ring] at hQ back' hg0
  rw [← eps_pow,show a*(p*n)*2^(k+1) = m*n by unfold m; ring] at hg0
  obtain ⟨g',hg',ht',hg1,back''⟩ := Model.purify (G := Q) (by omega) g hg hm
    (by rw [hsQ]; exact hg0)
  rw [hsQ] at hg1
  have h2 : HaarAt (k-1) (q*n) (a*(q*n)^a) (eps (a*(q*n))) := H hq
  rw [show q*n = edgeCost k*(3*(m*n)) by unfold q; ring] at h2
  obtain ⟨i,I,_,⟨V,hV,hd⟩,B,hB,hb,hback⟩ :=
    cut (by omega) hsQ hQ h2 (eps_pos _) g' hg' ht' hg1
  rw [show edgeCost k*(3*(m*n)) = q*n by unfold q; ring,
      show 3*(3*(m*n)) = r*n by unfold r; ring] at hd
  rw [show 3*(3*(m*n)) = r*n by unfold r; ring] at hb
  obtain ⟨A⟩ := I.frame V hV
  have hflat := flat A B (hn.trans (Nat.le_mul_of_pos_left _ (by unfold r m p; positivity))) hB hb
  apply (back (back' (back'' (hback hflat)))).mono
  · exact (Nat.add_le_add_right (Nat.add_le_add_right hd _) _).trans (hcost hn)
  · apply eps_le
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hr

theorem haar_bound (k : ℕ) (hk : 1 ≤ k) : HaarBound k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases h : 1 ≤ k
    · exact haar_step (k+1) (by omega) (ih h)
    · have he : k = 0 := by omega
      subst k
      exact haar_one

#print axioms haar_step
#print axioms haar_bound
end Cyclic.Orders.Nil
end
