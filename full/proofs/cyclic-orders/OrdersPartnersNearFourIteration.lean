import OrdersPartnersNearFourAdvance
import OrdersPartnersNearFourNoiseDefs
import OrdersBracketNearFourFourier

noncomputable section
namespace Cyclic.Orders.NearFour.Kernel
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Law
variable {ω ι τ σ α β : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ] [Fintype α] [Fintype β]
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : ℝ} {n r : ℕ}

open scoped ComplexConjugate

def read (p : Law G) (y : Fourier.Char G) := ∑ z, (p.mass z:ℂ) * y z

lemma read_mul (p r : Law G) (y : Fourier.Char G) :
    read (p.conv r) y = read p y * read r y := by
  have hm (g : G → ℂ) :
      (∑ z, ((p.conv r).mass z:ℂ)*g z) =
        ∑ x, (p.mass x:ℂ) * ∑ w, (r.mass w:ℂ)*g (x+w) := by
    apply Complex.ext
    · simpa only [Law.avg,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero] using (avg_conv p r (fun x => (g x).re))
    simpa only [Law.avg,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,add_zero] using (avg_conv p r (fun x => (g x).im))
  unfold read
  rw [hm,Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum,Finset.mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [AddChar.map_add_eq_mul]
  ring

omit [Fintype ι] in
lemma read_merge (V : ι → Law G) (z : ι × ι) (y : Fourier.Char G) :
    ‖read (sym (merge V z)) y‖ ≤ ‖read (sym (V z.1)) y‖ ∧
    ‖read (sym (merge V z)) y‖ ≤ ‖read (sym (V z.2)) y‖ := by
  have he : sym (merge V z) = (sym (V z.1)).conv (sym (V z.2)) := by
    rw [merge,← sym_conv,Law.dif,show (sym (V z.2)).opp = sym (V z.2) from opp_dif _ _]
  rw [he,read_mul,norm_mul]
  exact ⟨mul_le_of_le_one_right (norm_nonneg _) (moment_le_one _ _),
    mul_le_of_le_one_left (norm_nonneg _) (moment_le_one _ _)⟩

theorem iterate {μ : Law ι} {V : ι → Law G} {Z : Law G} {L : ℝ}
    (hz : Z.supply L) (hL : 2 ≤ L) (hq : 16 ≤ q)
    (hg : Real.log (Fintype.card G) ≤ q) (hr : q^8 ≤ r)
    (s : ℕ) (ht : ((s:ℝ)+10)^2 ≤ q) (n : ℕ) (hf : State μ V Z L 0 (r^s*n)) :
    ∃ (Ω : Type) (_ : Fintype Ω) (w : Law Ω) (W : Ω → Law G) (R : Ω → ι → Prop),
      Batch μ w R (2^s) ∧ State w W Z L s n ∧
      ∀ f i, R f i → ∀ y : Fourier.Char G, ‖read (sym (W f)) y‖ ≤ ‖read (sym (V i)) y‖ := by
  induction s generalizing n with
  | zero =>
    rw [pow_zero,one_mul] at hf
    rw [pow_zero]
    exact ⟨ι,inferInstance,μ,V,_,.one,hf,by intro f i h y; change f = i at h; rw [h]⟩
  | succ s ih =>
    rw [pow_succ,mul_assoc] at hf
    obtain ⟨Ω,inst,w,W,R,hR,hs,hy⟩ := ih (by push_cast at ht; nlinarith only [ht,Nat.cast_nonneg (α := ℝ) s]) (r*n) hf
    have ht' : ((s:ℝ)+10)^2 ≤ q := by push_cast at ht; nlinarith only [ht,Nat.cast_nonneg (α := ℝ) s]
    rw [pow_succ,mul_two]
    refine ⟨Ω × Ω,inferInstance,w.prod w,merge W,_,hR.pair,advance hz hL hq hg hr ht' hs,?_⟩
    intro f i hi y
    rcases hi with h|h
    · exact (read_merge W f y).1.trans (hy _ _ h _)
    exact (read_merge W f y).2.trans (hy _ _ h _)

#print axioms iterate

end Cyclic.Orders.NearFour.Kernel
end
