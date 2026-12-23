import OrdersReturnVariableWeak

/-! Apply the common projection, divide the retained readouts by its
integer scale, and enumerate the residual slot functions. The size of
the alphabet is charged to the original rows, regardless of the scale. -/
noncomputable section
namespace Cyclic.Orders.Agreement.RowReturn
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
variable {k j d L n m r a b : ℕ} {H : Type} [AddCommGroup H] {η : ℝ}

variable {D : ℕ} {P : Fin d → H → ℝ} {z : Rows k d H}
  {f : Params k H → Word k → H → ℝ} {S : Finset (H → ℝ)}

def amount (k L D : ℕ) :=
  L + D + (bits k L)^7 + count L + (L*radius k D + 1)

lemma amount_rate (k c : ℕ) : Propagate.Rate (fun L => amount k L ((input L)^c)) := by
  open Propagate.Rate in
    have x := Propagate.Rate.self
    have b := Propagate.Rate.const 2
    have h : Propagate.Rate count := ((x.add b).mul x).add x
    have l : Propagate.Rate input := h.add ((x.mul x).add x)
    have t := Propagate.Rate.const (2^k)
    exact ((((x.add (l.pow c)).add (((Propagate.Rate.const k).add x).add b |>.pow 7)).add h).add
      ((x.mul ((l.pow c).add ((t.add t).add t))).add (Propagate.Rate.const 1)))

lemma shift_alphabet (hLD : L ≤ D) (hd : d ≤ L) (hN : amount k L D ≤ n)
    (hl : ∀ g ∈ S, NP (j-1) L g) (res : R d → H → ℝ)
    (hr : ∀ x, (npBalls H (j-1) D).near (d*radius k D) (res x)) :
    ∀ g ∈ catalog L S res, (npBalls H (j-1) n).near n g := by
  intro g hg
  obtain ⟨⟨v,u⟩,hv,rfl⟩ := mem_image.mp hg
  have hh := (npBalls H (j-1) D).triangle (hr (decode v))
    (((hl _ (mem_product.mp hv).2).mono hLD).near)
  unfold amount at hN
  exact (npBalls H (j-1) n).mono (by
    have := Nat.mul_le_mul_right (radius k D) hd
    omega) (npBalls_weaken hh (by omega))

theorem finish [Fintype H] (hL : 2 ≤ L) (hd : d ≤ L) (hLD : L ≤ D)
    (hN : amount k L D ≤ n) {g : H → ℝ} (hp : ∀ i, NP j L (P i))
    (hS : S.card ≤ 2^L) (hl : ∀ g ∈ S, NP (j-1) L g)
    (hz : ∀ c w i, |z c w i| ≤ (2:ℤ)^L) (hf : ∀ c w, f c w ∈ S)
    (ha : pr (fun c => ¬assigned g P z f c) ≤ η)
    (hm : MetricLaws (npBalls H (j-1) D) D (moment (combined P z f)) j η) :
    ReducedExpansion k j n η g := by
  have hq : L ≤ bits k L := by unfold bits; omega
  have h₀ (c w) : (npBalls H (j-1) D).near 1 (f c w) :=
    ((hl _ (hf c w)).mono hLD).near
  let X := rows z (ok j (npBalls H (j-1) D) D (combined P z f))
  obtain ⟨q,π,_,_,hπ,hsize,hr⟩ := projection (hL.trans hq) (hd.trans hq)
    P X (rows_short hz) (rows_near h₀)
  let Q := fun i => (q:ℚ)⁻¹ • P i
  let res := fun x => read P x - read Q (π x)
  have ht := hN
  unfold amount at ht
  have hln : L ≤ n := by omega
  refine ⟨d,hd.trans hln,Q,fun i => ((hp i).qsmul _).mono hln,fun c w => π (z c w),
    ?_,rows_laws π hm hπ,catalog L S res,?_,shift_alphabet hLD hd hN hl res hr,?_⟩
  · intro c w i
    exact (hsize _ (fun a => (hz c w a).trans
      (pow_le_pow_right₀ (by norm_num) hq)) i).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · exact (catalog_card hd hS res).trans (Nat.pow_le_pow_right (by decide) (by omega))
  · apply (pr_mono ?_).trans ha
    intro c hc he
    apply hc
    refine ⟨fun w => res (z c w) + f c w,fun w => listed (hz c w) (hf c w),?_⟩
    apply he.trans
    refine sum_congr rfl fun w _ => ?_
    simp only [res,Pi.add_apply,Pi.sub_apply,read_at]
    abel

#print axioms finish
end Cyclic.Orders.Agreement.RowReturn
end
