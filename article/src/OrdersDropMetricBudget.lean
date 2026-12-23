import OrdersDropMetricAssembly

noncomputable section
namespace Cyclic.Orders.Drop.Metric
open Finset Module Sharp Cube Ordered Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false

def scale (c L : ℕ) := (3*L+2) + c*(L+1) + c*(16*L) + (L+1)*(c*(16*L))

def budget (c L : ℕ) :=
  let a := scale c L
  a + width L L + (test a)^5 + endBits (anchor a) + (charge a 1 + L*charge a 1)

lemma budget_growth (c : ℕ) : Growth (budget c) := by
  have l := Growth.base
  have hc := Growth.const c
  have h₁ := Growth.const 1
  have h₂ := Growth.const 2
  have h₃ := Growth.const 3
  have hu := hc.mul ((Growth.const 16).mul l)
  have ha : Growth (scale c) :=
    ((((h₃.mul l).add h₂).add (hc.mul (l.add h₁))).add hu).add ((l.add h₁).mul hu)
  have ht := (ha.pow 5).pow 5
  have hb := (h₃.mul (ht.pow 30)).add h₂
  have hq := h₃.mul (ha.mul (ha.mul h₁))
  exact (((ha.add (l.add (((Growth.const 10).mul l).mul l))).add (ht.pow 5)).add
    ((hb.add (hb.pow 30)).add h₁)).add (hq.add (l.mul hq))

def Difference (m r c : ℕ) :=
  ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
    {d L n : ℕ} {T : Tab m r H (X d)} {C : Balls V},
    (∀ p x z, Short.SmallVec (2^L) (T p x z)) → ∀ D : Mat d V,
    Err m r n (C.near n) (readout T D) →
    ∃ G, E m r (c*n) (T-G) ∧
      (∀ p x z, Short.SmallVec (2^(c*(L+1))) (G p x z)) ∧
      ∀ p x z, C.near (c*n) (D (G p x z))

def Comparison (m r : ℕ) :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ {n L t d e : ℕ}, 2 ≤ n → n ≤ L →
    ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (B : Balls V), Short.Lift.Stable B →
      ∀ {A : Finset V} {F : H → Tab m r H V} {P : Fin e → V} {T : Tab m r H (X d)}
        {S : H → Prop} {M : H → Mat d V},
        Eq5 B A t n L F P T S M → Eq6 B A (L^C*t) (C*n) (L^C) F P T S M

lemma compare_of_difference {m r c : ℕ} (hdif : Difference m r c) : Comparison m r := by
  obtain ⟨b,hb⟩ := budget_growth c
  let C := b+18+c*16
  refine ⟨C,by unfold C; omega,?_⟩
  intro n L t d e hn hl H V _ _ _ _ B hB A F P T S M h
  let a := scale c L
  have ha : 3*L+2 ≤ a := by unfold a scale; omega
  have hd := h.dim
  have he := h.width
  have hq : a + width L L + (test a)^5 + endBits (anchor a) +
      (charge a 1 + L * charge a 1) ≤ L^C :=
    (hb L (hn.trans hl)).trans (Nat.pow_le_pow_right (by omega) (by unfold C; omega))
  refine assemble hB hn h ha (fun D hD => ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨G,hG,hg,hx⟩ := hdif (C:=combined B t L P) (n:=16*n) h.code.2.2 D hD
    have hc : c*(16*n) ≤ c*(16*L) := Nat.mul_le_mul_left c (Nat.mul_le_mul_left 16 hl)
    have hle : c*(16*n) ≤ a := by unfold a scale; omega
    have hll : (L+1)*(c*(16*n)) ≤ a :=
      (Nat.mul_le_mul_left (L+1) hc).trans (by unfold a scale; omega)
    exact certify hB (by omega) (by omega) D G
      (hG.mono (by rw [←mul_assoc]; exact Nat.mul_le_mul_right _ (by unfold C; omega)))
      (fun p x z => (hg p x z).bits_mono (by unfold a scale; omega))
      (fun p x z => (from_combined (hx p x z)).mono (Nat.mul_le_mul_right _ hle)
        (fun _ hh => hh.mono hll))
  · exact Nat.mul_le_mul_right _ (by unfold C; omega)
  · exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
  · refine le_trans (b:=(charge a 1 + L*charge a 1)*t) ?_ (Nat.mul_le_mul_right _ (by omega))
    have hh : charge a t = charge a 1*t := by unfold charge; ring
    rw [hh,add_mul,mul_assoc L]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hd) _
  · refine le_trans (b:=width L L) ?_ (by omega)
    unfold width
    gcongr
  · omega
  · omega
  · omega

end Cyclic.Orders.Drop.Metric
end
