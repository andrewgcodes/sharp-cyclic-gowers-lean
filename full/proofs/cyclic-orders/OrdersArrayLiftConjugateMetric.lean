import OrdersArrayLiftRecoverLeft

/-! The corrected maps act on the entire coefficient
model. Both distance estimates hold uniformly over all
integer sites in the requested box. -/
noncomputable section
namespace Cyclic.Orders.Joint.ArrayLift
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {d k m n i j A : ℕ} {w : Fin d → ℕ}
open Nil (Vec Model Cross)
open MvPolynomial
variable {G : Model d} {X Y : Sample m → Vec d}
variable {P Q : MvPolynomial (Fin m) ℝ}
variable {x : Vec d}
variable {I : Sample m → Vec d} {z : Sample m} {K : ℝ}


theorem site_priced (h : Closed G m) (hs : SignedAxes G) {B : Sample m → Vec d}
    (hb : ∀ a, Small (G.w a) (fun z => B z a)) (hp : profile G.w G.step A n)
    (hk : 1 ≤ G.step) (hn : 1 ≤ n) (hm : m ≤ A*n)
    (hz : Nil.integral z) (hbox : ∀ a, |z a| ≤ (2:ℝ)^n) (u v : Vec (dim G m)) :
    let H := (raw G m h).model
    let L := (2:ℝ)^(chainRate G.step A*n)
    G.wordDist (readSite G m h (B z) z u) (readSite G m h (B z) z v) ≤ L * H.wordDist u v ∧
    G.dist (readSite G m h (B z) z u) (readSite G m h (B z) z v) ≤ L * H.dist u v := by
  obtain ⟨hw,hd⟩ := read_box h hs hb (one_le_pow₀ (by norm_num)) hz hbox u v
  have ht := (bound_siteCost hn hm (hp.size hk)).2
  have he : siteRate G.step A*n ≤ chainRate G.step A*n :=
    Nat.mul_le_mul_right _ (Nat.le_add_right ..)
  let H := (raw G m h).model
  have h₀ : 0 ≤ H.wordDist u v :=
    (H.dist_nonneg _ _).trans (H.compare_word _ _).1
  refine ⟨hw.trans (mul_le_mul_of_nonneg_right
    (ht.trans (pow_le_pow_right₀ (by norm_num) he)) h₀),?_⟩
  rw [← mul_assoc] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right (bound_chainCost hp hk hn hm).2
    (H.dist_nonneg _ _))

theorem conjugate_priced (h : Closed G m) (hs : SignedAxes G)
    (hi : Filtered G.w 0 I) (hz : IntegerFamily I)
    (hb : ∀ a, Small (G.w a) (fun z => correction G X I z a))
    (hp : profile G.w G.step A n) (hk : 1 ≤ G.step) (hn : 1 ≤ n) (hm : m ≤ A*n)
    (ht : Nil.integral z) (hbox : ∀ a, |z a| ≤ (2:ℝ)^n) (x y : Vec d) :
    let H := (raw G m h).model
    let L := (2:ℝ)^(chainRate G.step A*n)
    let f := conjugateMap h hi
    G.wordDist (G.mul (X z) x) (G.mul (X z) y) ≤ L * H.wordDist (f x) (f y) ∧
    G.dist (G.mul (X z) x) (G.mul (X z) y) ≤ L * H.dist (f x) (f y) := by
  have he := recover_left h hi hz X ht
  dsimp only
  rw [word_congr (he x) (he y),G.dist_congr (he x) (he y)]
  exact site_priced h hs (B:=correction G X I) hb hp hk hn hm ht hbox _ _

#print axioms site_priced
#print axioms conjugate_priced

end Cyclic.Orders.Joint.ArrayLift
end
