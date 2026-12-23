import OrdersApexQualitative
import OrdersFibreInverse

/-! From quantitative prime tests directly to a finite menu of integer
curves. Only finiteness at each fixed scale is needed, so no readout
normalization or quantitative suspension estimate enters this bridge. -/
noncomputable section
namespace Cyclic.Orders
open Nil Balance Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {k d : ℕ} {M ε : ℝ}

namespace Nil

def basicHeight (k : ℕ) (M : ℝ) := ⌈M * (M * M^(k+1))^(k+1)⌉₊

theorem Model.ChartBound.presentation {G : Model d} (h : G.ChartBound M) :
    G.PresentationHeight (basicHeight G.step M) := by
  have hm := h.one
  have hn (i : Fin d) : ‖axis i 1‖ ≤ 1 := by rw [Coord.norm_axis,abs_one]
  have hp (i j : Fin d) : ‖G.mul (axis i 1) (axis j 1)‖ ≤ M := by
    simpa only [one_pow,mul_one] using h.mul_bound 1 le_rfl _ _ (hn i) (hn j)
  let R := M * M^(G.step+1)
  have hr : M ≤ R := le_mul_of_one_le_right (zero_le_one.trans hm) (one_le_pow₀ hm)
  intro i j l
  refine (Coord.abs_coord_le _ l).trans ?_
  exact (h.mul_bound R (hm.trans hr) _ _ ((hp i j).trans hr)
    (h.inv_bound M hm _ (hp j i))).trans (Nat.le_ceil _)

theorem Balance.curve_net (G : Model d) (hk : G.step = k) (hm : 1 ≤ M) (he : 0 < ε) :
    ∃ S : Finset (Entry (k+1)), ∀ {p : ℕ} [NeZero p] {u : ZMod p → Vec d}, G.Polynomial u →
      ∀ {F : Vec d → ℂ}, G.Decoder 1 M F →
      ∃ A ∈ S, ∃ g : ℤ → Vec A.dim, A.model.Curve g ∧
        ∀ x : ZMod p, ‖F (u x) - A.block g x‖ ≤ ε := by
  obtain ⟨T,ht,hT⟩ := bounded_net (X := G.Space) hm he
  let A : T → Entry (k+1) := fun t => ⟨d,G,hk,t.val,ht t.val t.property⟩
  refine ⟨T.attach.image A,?_⟩
  intro p _ u hu F hf
  obtain ⟨v,hv,hb,hl⟩ := hf.quotient (zero_le_one.trans hm)
  obtain ⟨w,hw,hclose⟩ := hT ⟨v,hl.continuous⟩ hb hl
  obtain ⟨g,hg,heq⟩ := hu.lift_zmod
  refine ⟨A ⟨w,hw⟩,mem_image_of_mem _ (mem_attach ..),g,hg,?_⟩
  intro x
  have hx : G.EquivMod (g x.val) (u x) := by
    simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using heq x.val
  change ‖F (u x) - w (G.project (g x.val))‖ ≤ ε
  rw [G.project_eq.mpr hx,← hv]
  exact hclose _

end Nil

namespace Fibre

theorem test_menu (k B : ℕ) (he : 0 < ε) :
    ∃ S : Finset (Entry (k+1)), ∀ {p : ℕ} [NeZero p] {f : ZMod p → ℂ}, Test k B f →
      ∃ A ∈ S, ∃ g : ℤ → Vec A.dim, A.model.Curve g ∧
        ∀ x : ZMod p, ‖conj (f x) - A.block g x‖ ≤ ε := by
  let M := (2:ℝ)^B
  have hm : 1 ≤ M := one_le_pow₀ (by norm_num)
  let T (i : Fin (B+1)) :=
    {G : Model i.val // G.step = k ∧ G.PresentationHeight (basicHeight k M)}
  let _ : ∀ i, Fintype (T i) := fun i => (Lower.finite_models i.val k (basicHeight k M)).fintype
  choose S hS using fun (i : Fin (B+1)) (G : T i) => curve_net G.val G.property.1 hm he
  refine ⟨univ.biUnion (fun i => univ.biUnion (S i)),?_⟩
  intro p _ f hf
  obtain ⟨d,hd,G,hk,hG,u,hu,F,hF,hf⟩ := hf.conj
  let i : Fin (B+1) := ⟨d,Nat.lt_succ_of_le hd⟩
  have hp := hG.presentation
  rw [hk] at hp
  let J : T i := ⟨G,hk,hp⟩
  obtain ⟨A,hA,g,hg,hclose⟩ := hS i J hu hF
  exact ⟨A,mem_biUnion.mpr ⟨i,mem_univ _,mem_biUnion.mpr ⟨J,mem_univ _,hA⟩⟩,
    g,hg,fun x => by rw [← show F (u x) = conj (f x) from hf x];exact hclose x⟩

theorem Prime.qualitative (h : Prime (k+1) (@Test k)) : Balance.Qualitative (k+1) := by
  obtain ⟨C,_,H⟩ := h.bound
  obtain ⟨_,_,sc⟩ := scale_exact 1 1 1 0 le_rfl le_rfl
  intro δ hδ hd
  obtain ⟨n,hn,he,_,_⟩ := sc δ hδ hd
  rw [pow_one] at he
  obtain ⟨P,hP⟩ := H n hn
  have hη := eps_pos (C*n)
  obtain ⟨S,hS⟩ := test_menu k (n^C) (half_pos hη)
  refine ⟨_,S,P,half_pos hη,?_⟩
  intro p _ hp hlarge f hf hu
  obtain ⟨b,hb,_,hc⟩ := hP δ he p hp hlarge f hf
    ((div_le_self hδ.le (by norm_num : (1:ℝ) ≤ 2048)).trans hu)
  obtain ⟨A,hA,g,hg,hclose⟩ := hS hb
  refine ⟨A,hA,g,hg,?_⟩
  have hb' : Sharp.eps (C*n) ≤ ‖Regular.correlation f (fun x => conj (b x))‖ := by
    simpa only [Regular.correlation,starRingEnd_self_apply,Gowers.corr] using hc
  have hdiff : ‖Regular.correlation f (fun x => conj (b x))‖ -
      ‖Regular.correlation f (A.block g)‖ ≤ Sharp.eps (C*n)/2 :=
    (block_correlation hf).trans (expect_le univ_nonempty (fun x _ => hclose x))
  linarith only [hb',hdiff]

end Fibre

theorem sharp_dimension_of_fibre (hk : 1 ≤ k) (h : Fibre.Prime (k+1) (@Fibre.Test k)) :
    Goal.SharpDimension (k+1) :=
  sharp_dimension_of_qualitative (by omega) h.qualitative

#print axioms Nil.Model.ChartBound.presentation
#print axioms Fibre.test_menu
#print axioms Fibre.Prime.qualitative
#print axioms sharp_dimension_of_fibre
end Cyclic.Orders
end
