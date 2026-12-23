import OrdersLowerExactFourAlgebra
import OrdersBracketNearFourAverage
import OrdersGowersExactFourTone
import OrdersDescentExactFourEdge

/-! Promotion in the one remaining axis. Two matched guarded points
in a translate of a finite progression give an exact multiple of the
small displacement. Neither the progression nor the radius depends
on the desired precision of the first slot. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact.HallProof
open Sharp (eps)
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {p m r b n Q : ℕ} [NeZero p]
  {γ : Fin m → ZMod p} {χ : Fin r → ZMod p} {Z : ZMod p → Vec m}

lemma integral_secant {x y u : ZMod p} {j : ℕ} {v : Vec m}
    (hZ : ∀ t, Congruent γ t (Z t)) (hv : Congruent γ u v)
    (he : y-x = j • u) : Nil.integral (Z y - Z x - (j:ℝ) • v) := by
  intro i
  obtain ⟨a,ha⟩ := hZ x i
  obtain ⟨c,hc⟩ := hZ y i
  obtain ⟨d,hd⟩ := hv i
  obtain ⟨k,hk⟩ := Test.turn_of_cast (a := γ i*y)
    (d := ((γ i*x).val:ℤ) + j*((γ i*u).val:ℤ)) (by
      rw [sub_eq_iff_eq_add'.mp he]
      simp [nsmul_eq_mul,mul_add,mul_left_comm])
  simp only [Int.cast_add,Int.cast_natCast,Int.cast_mul,add_div,mul_div_assoc] at hk
  refine ⟨c-a-j*d-k,?_⟩
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Int.cast_sub,Int.cast_mul,Int.cast_natCast]
  linear_combination hc - ha - (j:ℝ)*hd - hk

lemma guarded_secant {b : ZMod p → Vec m} {w : ZMod p → ℂ}
    (hb : Stable ((2:ℝ)^n) b w) (hc : ∀ t, Congruent γ t (b t))
    {x y u : ZMod p} {j : ℕ} {v : Vec m} (hw : w x = 1)
    (hv : Congruent γ u v) (he : y-x = j • u) (hj : j ≤ 2^n)
    (hl : ‖v‖ ≤ eps (2*n+1)) : b y - b x = (j:ℝ) • v := by
  have h := (hb.2.2.2 x y _ (integral_secant hc hv he)).2
  apply h.resolve_right
  rw [hw,norm_one,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
  have hj' : (j:ℝ) ≤ 2^n := by exact_mod_cast hj
  apply not_le.mpr
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (mul_le_mul hj' hl (norm_nonneg _) (by positivity)) (by positivity))
  rw [eps,pow_succ,show 2*n = n+n by omega,pow_add]
  field_simp
  norm_num

theorem secant {P : ZMod p → Prop} {s : ZMod p}
    (hz : Lifts n Z) (hs : StableGrid n Z) (hc : ∀ t, Congruent γ t (Z t))
    (hn : 2 ≤ n) (hp : eps n ≤ Cube.pr P) {v : Vec m}
    (hv : smallActive γ χ (eps (2*(12*n)+1)) v) :
    ∃ a, P a ∧ ∃ c, P c ∧ ∃ j : ℕ, 0 < j ∧ j ≤ 2^(12*n) ∧
      edge Z s c - edge Z s a = (j:ℝ) • v := by
  obtain ⟨b,w,hb,hc',hpop⟩ := Guard.edge_section hn hz hs hc s P hp
  let T := univ.filter (fun x => P x ∧ b x = edge Z s x ∧ w x = 1)
  have hT : eps (12*n) ≤ Cube.pr (· ∈ T) := by simpa only [T,mem_filter,mem_univ,true_and] using hpop
  obtain ⟨u,hγ,_,rfl⟩ := hv
  let f := fun i : Fin (2^(12*n)+1) => i.val • u
  obtain ⟨x,i,j,hij,h₁,h₂⟩ := ShortGrid.two_hits (ShortGrid.pr_card hT) f
  obtain ⟨_,ha,hbe,hw⟩ := mem_filter.mp h₁
  obtain ⟨_,hd,hbe',_⟩ := mem_filter.mp h₂
  have hlt : i.val < j.val := hij
  refine ⟨_,ha,_,hd,j.val-i.val,by omega,by omega,?_⟩
  rw [← hbe,← hbe']
  have he : x+f j-(x+f i) = (j.val-i.val) • u := by
    rw [add_sub_add_left_eq_sub]
    unfold f
    rw [← natCast_zsmul,← natCast_zsmul,← natCast_zsmul,Nat.cast_sub hlt.le,sub_smul]
  refine guarded_secant hb hc' hw (Test.vec_congr γ u) he (by omega) ?_
  apply (pi_norm_le_iff_of_nonneg (eps_pos _).le).mpr
  intro k
  rw [Real.norm_eq_abs]
  exact hγ k

theorem promote {P : ZMod p → Prop} {s : ZMod p} {T : Tri m} {R S δ : ℝ}
    (hz : Lifts n Z) (hs : StableGrid n Z) (hc : ∀ t, Congruent γ t (Z t))
    (hn : 2 ≤ n) (hp : eps n ≤ Cube.pr P)
    (h : ∀ x, P x → Trial γ χ T Q R S δ (edge Z s x)) :
    ∀ z, smallActive γ χ (eps (2*(12*n)+1)) z →
      Trial γ χ T (2^(12*n)*Q^2) R S (2*δ) z := by
  intro z hz'
  obtain ⟨a,ha,c,hc,j,hj,hj',he⟩ := secant (s := s) hz hs hc hn hp hz'
  exact (h c hc).gap (h a ha) hj hj' he

#print axioms promote
end Cyclic.Orders.NearFour.Exact.HallProof
end
