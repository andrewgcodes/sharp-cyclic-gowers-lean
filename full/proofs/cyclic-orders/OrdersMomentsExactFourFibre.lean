import OrdersMomentsExactFourKernel

/-! A finite cover of the coordinate torus followed by one joint choice
of the kernel value. All losses occur before the radix count. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Module Finset
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Saturate

variable {p d L J : ℕ} [NeZero p] {U : Fin d → ZMod p}
  {V : Type} [AddCommGroup V] {M : ZMod p → V}

lemma eighth (hL : 3 ≤ L) : eps L ≤ 1/8 := by
  unfold eps
  exact one_div_le_one_div_of_le (by norm_num) ((by norm_num : (8:ℝ) ≤ 2^3).trans
    (pow_le_pow_right₀ (by norm_num) hL))

def bin (L : ℕ) (x : ZMod p) : Fin (2^(L+1)) :=
  ⟨⌊(2:ℝ)^L * (1+center x)⌋₊,by
    apply Nat.floor_lt (mul_nonneg (by positivity)
      (by linarith [(abs_le.mp (center_bound x)).1])) |>.mpr
    push_cast
    rw [pow_succ]
    exact mul_lt_mul_of_pos_left (by linarith [(abs_le.mp (center_bound x)).2]) (by positivity)⟩

omit [NeZero p] in
lemma bin_distance {x y : ZMod p} (h : bin L x = bin L y) :
    |center x - center y| ≤ eps L := by
  have he : ⌊(2:ℝ)^L * (1+center x)⌋₊ = ⌊(2:ℝ)^L * (1+center y)⌋₊ := congrArg Fin.val h
  have h₁ (z : ZMod p) := Nat.floor_le
    (show 0 ≤ (2:ℝ)^L*(1+center z) from mul_nonneg (by positivity)
      (by linarith [(abs_le.mp (center_bound z)).1]))
  have h₂ (z : ZMod p) := Nat.lt_floor_add_one ((2:ℝ)^L*(1+center z))
  have ha := h₁ x
  have hb := h₂ x
  rw [he] at ha hb
  rw [eps,le_div_iff₀ (by positivity),← abs_of_pos (by positivity : 0 < (2:ℝ)^L),
    ← abs_mul,abs_le]
  constructor <;> linarith only [ha,hb,h₁ y,h₂ y]

lemma bohr_cell (U : Fin d → ZMod p) (hL : 3 ≤ L) :
    ∃ s : Finset (ZMod p), s.Nonempty ∧ p ≤ 2^((L+1)*d)*s.card ∧
      ∀ x ∈ s, Bohr U (eps L) x := by
  let f := fun x : ZMod p => fun i => bin L (U i*x)
  obtain ⟨t,ht,hc,hf⟩ := big_fibre f
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,ZMod.card,← pow_mul] at hc
  obtain ⟨o,ho⟩ := ht
  let s := t.image (fun x => x-o)
  have hs : s.card = t.card := card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  refine ⟨s,⟨o-o,mem_image_of_mem _ ho⟩,by rw [hs];exact hc,?_⟩
  intro x hx i
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  have h := bin_distance (congrFun (hf _ hy _ ho) i)
  rw [mul_sub,center_sub (h.trans_lt ((eighth hL).trans_lt (by norm_num)))]
  exact h

set_option maxHeartbeats 400000 in
lemma kernel_cell (hL : 3 ≤ L) (hm : Respects U M)
    (hj : (univ.filter (Bohr U (eps L)) |>.image M).card ≤ 2^J) :
    ∃ S : Finset (ZMod p), S.Nonempty ∧ p ≤ 2^((L+1)*d+J)*S.card ∧ ∀ s ∈ S, M s = 0 := by
  obtain ⟨t,ht,hc,hf⟩ := bohr_cell U hL
  let I := (univ.filter (Bohr U (eps L))).image M
  have : Nonempty ↥t := ht.to_subtype
  let f : ↥t → ↥I := fun x =>
    ⟨M x,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hf _ x.property⟩)⟩
  have : Nonempty ↥I := ⟨f (Classical.arbitrary _)⟩
  obtain ⟨s,hs,hc',he⟩ := big_fibre f
  obtain ⟨o,ho⟩ := hs
  let S := s.image (fun x => x.val - o.val)
  have hcard : S.card = s.card :=
    card_image_of_injective _ (fun _ _ h => Subtype.ext (sub_left_inj.mp h))
  refine ⟨S,⟨o.val-o.val,mem_image_of_mem _ ho⟩,?_,?_⟩
  · rw [Fintype.card_coe,Fintype.card_coe] at hc'
    rw [hcard,pow_add,mul_assoc]
    exact hc.trans (Nat.mul_le_mul_left _ (hc'.trans (Nat.mul_le_mul_right _ hj)))
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  have h₁ : M x = M o := congrArg Subtype.val (he _ hx _ ho)
  have hh : gridLift U (x.val-o.val) = gridLift U x - gridLift U o := by
    ext i
    have ha := (abs_sub (center (U i*x.val)) (center (U i*o.val))).trans
      (add_le_add (hf _ x.property i) (hf _ o.property i))
    have hb : |center (U i*x.val) - center (U i*o.val)| < 1/2 := by linarith [eighth hL]
    apply Int.cast_injective (α := ℝ)
    simp only [gridLift,Pi.sub_apply,Int.cast_sub,rep_real,mul_sub,center_sub hb]
  obtain ⟨Γ,hΓ,h₀⟩ := hm
  have h := Γ.sub_mem (hΓ (x.val-o.val)) (Γ.sub_mem (hΓ x) (hΓ o))
  rw [Prod.mk_sub_mk,Prod.mk_sub_mk,hh,h₁,sub_self,sub_self,sub_zero] at h
  exact h₀ _ h

#print axioms kernel_cell
end Saturate
end Cyclic.Orders.NearFour.Exact
end
