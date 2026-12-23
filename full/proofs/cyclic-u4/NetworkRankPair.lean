import NetworkRank

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

open scoped Pointwise
open Cube (len values defects)
open Common
namespace RankBound
variable {A : Finset V} {e : ℕ} {K : ℝ}

def finalBits (n : ℕ) := rankBits (n^16)*n

def Covered (n : ℕ) (A : Finset V) (X Y Z : Fin d → V) (W : Fin k → V) :=
  ∀ u v w, Allowed n A X Y Z u v w → Box (2^rankBits (n^16)) W (ev X u)

theorem global_rank [Module ℚ V] (hrad : Gowers.Rank.Radial)
    (hn : 2 ≤ n) (hd : d ≤ n) (ha : A.card ≤ 2^n) (U : H → Fin d → V) :
    ∃ (k : ℕ) (W : Fin k → V) (E : H × H → Prop), k ≤ 100000*(1+d)^2 ∧
      num E ≤ size H^2/20 ∧ ∀ a b, ¬ E (a,b) → Covered n A (U a) (U b) (U (a+b)) W := by
  let R := fun a b => Allowed n A (U a) (U b) (U (a+b))
  have hr : Valid (2^(n^16)) U (alphabet A n) R := fun _ _ _ _ _ h => h
  have hs : n ≤ n^16 := Nat.le_self_pow (by decide) _
  obtain ⟨k,W,E,hk,hE,hg⟩ := network_rank hrad (hn.trans hs) (hd.trans hs) U
    (alphabet A n) (alphabet_bound ha hn) R hr
  exact ⟨k,W,E,hk,hE,fun a b he u v w h => (hg a b u v w ⟨he,h⟩).1⟩

lemma rank_ge (n : ℕ) : n ≤ rankBits n :=
  ((Nat.le_self_pow (by decide : 42 ≠ 0) n).trans (lift_ge _)).trans
    (Nat.le_self_pow (by decide : 6 ≠ 0) _)

lemma final_ge (n : ℕ) : n^17 ≤ finalBits n := by
  rw [pow_succ]
  exact Nat.mul_le_mul_right _ (rank_ge _)

lemma discharge_rank {D : ℕ} {x : V} {W : Fin k → V} (hn : 2 ≤ n) (hp : 0 < D)
    (hd : D ≤ minor n) (h : Box (2^rankBits (n^16)) W (D • x)) :
    Box (2^finalBits n) W x := by
  obtain ⟨q,c,hq,hq',hc,he⟩ := h
  have hm : 2^rankBits (n^16) * minor n ≤ 2^finalBits n := by
    unfold minor finalBits
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    have hh : n^10 ≤ rankBits (n^16) :=
      (Nat.pow_le_pow_right (by omega) (by decide : 10 ≤ 16)).trans (rank_ge _)
    exact (Nat.add_le_add le_rfl hh).trans
      ((mul_two _).symm.le.trans (Nat.mul_le_mul_left _ hn))
  have h₁ := (Nat.le_mul_of_pos_right _ (hp.trans_le hd)).trans hm
  exact ⟨q*D,c,Nat.mul_pos hq hp,(Nat.mul_le_mul hq' hd).trans hm,
    fun i => (hc i).trans h₁,by rw [mul_smul,he]⟩

variable {X Y Z F tX tY tZ tF : H → V} {U U' U'' : Fin d → V} {G : Fin e → V}
  {b b' b'' : H → Vec d} {f : H → Vec e} {W : Fin k → V}

omit [AddCommGroup H] [Fintype H] in
lemma good_remainder_rank (hn : 2 ≤ n) (he : e ≤ n) (hg : Covered n A U U' U'' W)
    (p : Short.Pivot f (radius n))
    (hx : ∀ x, X x ∈ A-A) (hy : ∀ x, Y x ∈ A-A) (hz : ∀ x, Z x ∈ A-A)
    (hb : ∀ x, Small (radius n) (b x)) (hb' : ∀ x, Small (radius n) (b' x))
    (hb'' : ∀ x, Small (radius n) (b'' x))
    (tx : ∀ x, X x = ev U (b x)) (ty : ∀ x, Y x = ev U' (b' x))
    (tz : ∀ x, Z x = ev U'' (b'' x))
    (hrow : ∀ x, X x + Y x - Z x = ev G (f x)) (x : H) :
    Box (2^rankBits (n^16)) W (remainder p X x) := by
  rw [← residual_eval p tx]
  apply hg _ (residual p b' x) (-(residual p b'' x))
  refine ⟨residual_small p hn he hb x,residual_small p hn he hb' x,?_,?_,?_,?_,?_⟩
  · intro i
    rw [Pi.neg_apply,Int.natAbs_neg]
    exact residual_small p hn he hb'' x i
  · rw [residual_eval p tx]
    exact remainder_mem p hn he hx x
  · rw [residual_eval p ty]
    exact remainder_mem p hn he hy x
  · rw [neg_eval,residual_eval p tz]
    exact Cube.voc_neg (remainder_mem p hn he hz x)
  · rw [neg_eval,residual_eval p tx,residual_eval p ty,residual_eval p tz,← sub_eq_add_neg]
    exact cancel p hrow x

variable [Module ℚ V]

theorem one_pair_rank (hn : 2 ≤ n) (he : e ≤ n) (hg : Covered n A U U' U'' W)
    (hx : ∀ x, X x ∈ A) (hy : ∀ x, Y x ∈ A) (hz : ∀ x, Z x ∈ A)
    (hX : Coords n K X U b tX) (hY : Coords n K Y U' b' tY)
    (hZ : Coords n K Z U'' b'' tZ) (hF : Coords n K F G f tF)
    (hrow : len (values (X+Y-Z-F)) ≤ K) :
    Split (2^finalBits n) K X f W (columns A n) := by
  obtain ⟨r,hr,ht⟩ := tag_classes hX.2.1 hY.2.1 hZ.2.1 hF.2.1 hrow
  have hf := diff_small hF.1 hn r
  obtain ⟨p⟩ := Short.exists_pivot (diff r f) hf
  have h₁ := diff_eq hX.2.2 (fun x => (ht x).1)
  have h₂ := diff_eq hY.2.2 (fun x => (ht x).2.1)
  have h₃ := diff_eq hZ.2.2 (fun x => (ht x).2.2.1)
  have h₄ := diff_eq hF.2.2 (fun x => (ht x).2.2.2.1)
  have h₅ := diff_row (X := X) (Y := Y) (Z := Z) (I := F) (r := r)
    (fun x => (ht x).2.2.2.2)
  have hgood := good_remainder_rank hn he hg p (diff_mem hx r) (diff_mem hy r) (diff_mem hz r)
    (diff_small hX.1 hn r) (diff_small hY.1 hn r) (diff_small hZ.1 hn r)
    h₁ h₂ h₃ (fun x => (h₅ x).trans (h₄ x))
  let P := readout p (diff r X)
  let u := fun y => X y - ev P (f y)
  let w := fun x => diff r X x - ev P (diff r f x)
  refine ⟨P,fun x => u (r x),w,readout_mem p hn he (diff_mem hx r),
    (factors r u).trans hr,?_⟩
  intro x
  constructor
  · apply discharge_rank hn p.D_pos (det_le p hn he)
    rw [show p.D • w x = remainder p (diff r X) x from readout_eq p _ x]
    exact hgood x
  · dsimp only [w,u,diff]
    rw [ev_sub]
    abel


#print axioms global_rank
#print axioms one_pair_rank

end RankBound
end Cyclic.Network
end
