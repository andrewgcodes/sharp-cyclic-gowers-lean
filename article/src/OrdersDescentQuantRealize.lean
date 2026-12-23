import OrdersDescentQuantCells
import OrdersDescentQuantExtension

/-! A packed orbit metric is enough to realize an array observable.
The real extension is exact on the sampled image, even with collisions. -/
noncomputable section
namespace Cyclic.Orders.Fibre
open Gowers Gowers.Glue
open scoped Classical
set_option autoImplicit false
variable {p k s B C r : ℕ} [NeZero p]

lemma Distance.realize {ρ : DistFn p s} (h : Distance k C ρ)
    {F : X p s → ℝ} (hu : unit F) {L : ℝ} (hL : L ≤ (2:ℝ)^B)
    (hf : ∀ x y, |F x - F y| ≤ L * ρ x y) :
    RealTest (@Test k) (B+C) F := by
  obtain ⟨d,hd,G,hs,hG,g,hg,R,hR,hR',he⟩ := h
  have hu' : (2:ℝ)^C ≤ 2^(B+C) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)
  have hLR : L*R ≤ (2:ℝ)^(B+C) := by
    rw [pow_add]
    exact mul_le_mul hL hR' (zero_le_one.trans hR) (by positivity)
  refine ⟨d,hd.trans (Nat.le_add_left _ _),G,hs,hG.mono hu',g,hg,?_⟩
  refine G.extend_real_unit g F (by positivity) hu (fun x y => ?_)
  have hx := hf x y
  rw [he,← mul_assoc] at hx
  exact hx.trans (mul_le_mul_of_nonneg_right hLR (G.dist_nonneg _ _))

lemma pack_budget (e : ℕ) (hB : 2 ≤ B) : B + B^e ≤ B^(e+2) := by
  calc
    _ ≤ B * B^e + B^e := Nat.add_le_add_right
      (Nat.le_mul_of_pos_right _ (by positivity)) _
    _ = B^e * (B+1) := by ring
    _ ≤ _ := by
      rw [pow_add]
      exact Nat.mul_le_mul_left _ (by nlinarith)

theorem Pack.realizes (h : Pack r) : RealizesAt r := by
  obtain ⟨e,H⟩ := h
  refine ⟨e+2,?_⟩
  intro p d B m _ L hd hdr hB hm hm' _ hL F hu hA
  obtain ⟨q,hq,hρ,hf⟩ := hA
  obtain ⟨ρ,hρ',hn⟩ := H hd hdr hB hm hm' q hq hρ
  have hnn (x y) : 0 ≤ ρ x y := by
    obtain ⟨_,_,G,_,_,g,_,R,hR,_,he⟩ := hρ'
    rw [he]
    exact mul_nonneg (zero_le_one.trans hR) (G.dist_nonneg _ _)
  have hr := hρ'.realize hu hL (fun x y => hf x y _ (hnn x y) (hn x y))
  have hcost := pack_budget e hB
  obtain ⟨a,ha,G,hs,hG,g,hg,J,hJ,hf⟩ := hr
  have hp : (2:ℝ)^(B+B^e) ≤ 2^(B^(e+2)) := pow_le_pow_right₀ (by norm_num) hcost
  refine ⟨a,ha.trans hcost,G,hs,hG.mono hp,g,hg,J,⟨hJ.1,fun x y => ?_⟩,hf⟩
  exact (hJ.2 x y).trans (mul_le_mul_of_nonneg_right hp (G.dist_nonneg _ _))

#print axioms Distance.realize
#print axioms Pack.realizes
end Cyclic.Orders.Fibre
end
