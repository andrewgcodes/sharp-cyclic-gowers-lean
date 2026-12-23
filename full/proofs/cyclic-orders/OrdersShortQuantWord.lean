import OrdersBinRep
import SharpControlWords

/-! Right translation as a weighted polynomial in both arguments.
Expanding just the first block in the binomial basis charges its weight
against the degree of the second block. -/
noncomputable section
namespace Cyclic.Orders.Nil.Bin
open Finset
open Sharp.Balance (Word)
open scoped Classical
set_option autoImplicit false
variable {d k l : ℕ} {G : Model d}

namespace Parametric

def Fits (G : Model d) (k : ℕ) (f : Vec d → Vec d → ℝ) : Prop :=
  ∃ c : Index G → Vec d → ℝ, (∀ z, Represents G (fun x => f x z) (fun a => c a z)) ∧
    (∀ a, k < grade G a → ∀ z, c a z = 0) ∧
    ∀ a, Word G.w (k - grade G a) (fun x _ => c a x)

variable {f g : Vec d → Vec d → ℝ}

lemma term (a : Index G) (ha : grade G a ≤ k) {c : Vec d → ℝ}
    (hc : Word G.w (k - grade G a) (fun x _ => c x)) :
    Fits G k (fun x z => c z * mon a.val x) := by
  refine ⟨fun b z => if b = a then c z else 0, ?_, ?_, ?_⟩
  · intro z x
    simp [ite_mul]
  · intro b hb z
    exact if_neg (by rintro rfl;omega)
  · intro b
    by_cases h : b = a
    · subst b; simpa using hc
    · simp only [if_neg h]; exact Word.zero

lemma add (hf : Fits G k f) (hg : Fits G k g) :
    Fits G k (fun x z => f x z + g x z) := by
  obtain ⟨c,hc,he,hp⟩ := hf
  obtain ⟨b,hb,hb',hq⟩ := hg
  refine ⟨fun a z => c a z + b a z,?_,fun a ha z => by simp [he _ ha,hb' _ ha],
    fun a => (hp a).add (hq a)⟩
  intro z x
  simp only [hc z x,hb z x,add_mul,sum_add_distrib]

lemma sum {ι : Type} [Fintype ι] {p : ι → Vec d → Vec d → ℝ}
    (hp : ∀ i, Fits G k (p i)) : Fits G k (fun x z => ∑ i, p i x z) := by
  choose c hc he hw using hp
  refine ⟨fun a z => ∑ i, c i a z,?_,fun a ha z => sum_eq_zero fun i _ => he i a ha z,
    fun a => Word.sum (F := fun i x _ => c i a x) (fun i _ => hw i a)⟩
  intro z x
  simp only [fun i => hc i z x,sum_mul]
  rw [sum_comm]

lemma left (i : Fin d) (hf : Fits G k f) (hl : G.w i + k ≤ G.step) :
    Fits G (G.w i+k) (fun x z => x i * f x z) := by
  obtain ⟨c,hc,he,hp⟩ := hf
  have heq : ∀ x z, f x z = ∑ a, c a z * mon a.val x := fun x z => hc z x
  simp_rw [heq,mul_sum]
  apply sum
  intro a
  by_cases ha : k < grade G a
  · simp only [he a ha,zero_mul,mul_zero]
    simpa using term (k := G.w i+k) (zero G) (by simp [zero,grade])
      (c := fun _ => 0) Word.zero
  have hh : weight G.w (a.val + Pi.single i 1) ≤ G.w i+k := by
    rw [weight_add,weight_single,mul_one]
    unfold grade at ha
    omega
  let b : Index G := ⟨_,hh.trans hl⟩
  have hgrade : grade G b = grade G a + G.w i := by
    change weight G.w (a.val + Pi.single i 1) = _
    rw [weight_add,weight_single,mul_one]; rfl
  have hm := term (k := G.w i+k) b hh (c := fun z => (((a.val i : ℚ)+1:ℚ):ℝ)*c a z)
    (((hp a).scale ((a.val i:ℚ)+1)).mono (by omega))
  have hn := term (k := G.w i+k) a (by omega) (c := fun z => ((a.val i:ℚ):ℝ)*c a z)
    (((hp a).scale (a.val i)).mono (by omega))
  convert add hm hn using 1
  funext x z
  rw [mul_left_comm,shift_mon]
  simp only [b,Rat.cast_add,Rat.cast_one,Rat.cast_natCast]
  ring

theorem expand (h : Word G.w k f) (hk : k ≤ G.step) : Fits G k f := by
  induction h with
  | const q =>
    simpa only [zero,mon_zero,mul_one] using term (k := _) (zero G)
      (by simp [grade,zero]) (c := fun _ => (q:ℝ)) (Word.const q)
  | add _ _ ih ig => exact add (ih hk) (ig hk)
  | left i _ ih => exact left i (ih (by omega)) hk
  | @right k f i _ ih =>
    obtain ⟨c,hc,he,hp⟩ := ih (by omega)
    refine ⟨fun a z => z i * c a z,?_,fun a ha z => by simp only [he a (by omega),mul_zero],?_⟩
    · intro z x
      simp only [hc z x,mul_sum,mul_assoc]
    · intro a
      by_cases ha : k < grade G a
      · simp only [he a ha,mul_zero];exact Word.zero
      exact ((hp a).left i).mono (by omega)
  | mono h _ ih =>
    obtain ⟨c,hc,he,hp⟩ := ih (h.trans hk)
    exact ⟨c,hc,fun a ha => he a (h.trans_lt ha),fun a => (hp a).mono (by omega)⟩

lemma cross {w : Fin d → ℕ} (h : Cross w k f) : Word w k f := by
  induction h with
  | zero => exact Word.zero
  | pair i j => exact (Word.fst i).mul (Word.snd j)
  | left i _ ih => exact ih.left i
  | right i _ ih => exact ih.right i
  | scale q _ ih => exact ih.scale q
  | add _ _ ih ig => exact ih.add ig
  | mono e _ ih => exact ih.mono e

lemma bin (hf : Word G.w k f) (n : ℕ) :
    Word G.w (k*n) (fun x z => Period.bin n (f x z)) := by
  induction n with
  | zero => exact Word.one
  | succ n ih =>
    rw [Nat.mul_succ]
    simpa only [Period.bin_succ,div_eq_inv_mul,Rat.cast_inv,Rat.cast_add,Rat.cast_one,
      Rat.cast_natCast] using (ih.mul (hf.sub (.const n))).scale (((n:ℚ)+1)⁻¹)

lemma prod (G : Model d) (b : Index G) (s : Finset (Fin d)) :
    Word G.w (∑ i ∈ s, G.w i*b.val i)
      (fun x z => ∏ i ∈ s, Period.bin (b.val i) (G.mul x z i)) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact Word.one
  | @insert i s hi ih =>
    have h : Word G.w (G.w i) (fun x y => G.mul x y i) := by
      simpa only [sub_add_cancel] using (cross (G.law i)).add ((Word.fst i).add (Word.snd i))
    simp only [prod_insert hi,sum_insert hi]
    exact (bin h _).mul ih

end Parametric

theorem rho_word (G : Model d) (a b : Index G) :
    Word G.w (grade G b - grade G a) (fun x _ => rho G x a b) := by
  obtain ⟨c,hc,_,hw⟩ := Parametric.expand (G := G) (Parametric.prod G b univ) b.property
  have he : (fun x (_ : Vec d) => rho G x a b) = (fun x _ => c a x) := by
    funext x _
    exact congrFun ((column G x b).unique (hc x)) a
  rw [he]
  exact hw a

#print axioms rho_word
end Cyclic.Orders.Nil.Bin
end
