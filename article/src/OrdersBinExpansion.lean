import OrdersBinForm

/-! Increasing one exponent gives the triangular multiplication rule.
It yields an expansion supported in the original weighted degree. -/
noncomputable section
namespace Cyclic.Orders.Nil.Bin
open Finset
open scoped Classical
set_option autoImplicit false
variable {d k l : ℕ} {G : Model d} {f g : Vec d → ℝ}

lemma shift_mon (a : Fin d → ℕ) (i : Fin d) (x : Vec d) :
    x i * mon a x =
      ((a i : ℝ)+1) * mon (a+Pi.single i 1) x + a i * mon a x := by
  let R := ∏ j ∈ univ.erase i, Period.bin (a j) (x j)
  have hr : mon a x = Period.bin (a i) (x i) * R :=
    (mul_prod_erase univ (fun j => Period.bin (a j) (x j)) (mem_univ i)).symm
  have hs : mon (a+Pi.single i 1) x = Period.bin (a i+1) (x i) * R := by
    rw [mon,← mul_prod_erase _ _ (mem_univ i)]
    simp only [Pi.add_apply,Pi.single_eq_same]
    apply congrArg (Period.bin (a i+1) (x i) * ·)
    exact prod_congr rfl (fun j hj => by rw [Pi.single_eq_of_ne (mem_erase.mp hj).1,add_zero])
  rw [hr,hs,Period.bin_succ]
  field_simp
  ring

def Fits (G : Model d) (k : ℕ) (f : Vec d → ℝ) :=
  ∃ c : Index G → ℝ, Represents G f c ∧ ∀ a, k < grade G a → c a = 0

lemma Fits.term (a : Index G) (ha : grade G a ≤ k) : Fits G k (mon a.val) := by
  refine ⟨Pi.single a 1,?_,fun b hb => Pi.single_eq_of_ne (fun h => ?_) _⟩
  · intro x
    simp [Pi.single_apply,ite_mul]
  · subst b
    omega

lemma Fits.const (G : Model d) (k : ℕ) (r : ℝ) : Fits G k (fun _ => r) := by
  refine ⟨Pi.single (zero G) r,?_,?_⟩
  · intro x
    simp [Pi.single_apply,ite_mul,zero]
  · intro a ha
    exact Pi.single_eq_of_ne (by rintro rfl; simp [grade,zero] at ha) _

lemma Fits.scale (r : ℝ) (hf : Fits G k f) : Fits G k (fun x => r * f x) := by
  obtain ⟨c,hc,he⟩ := hf
  refine ⟨fun a => r * c a,fun x => ?_,fun a ha => by simp [he _ ha]⟩
  simp only [hc x,mul_sum,mul_assoc]

lemma Fits.add (hf : Fits G k f) (hg : Fits G k g) : Fits G k (fun x => f x + g x) := by
  obtain ⟨c,hc,he⟩ := hf
  obtain ⟨b,hb,hb'⟩ := hg
  refine ⟨fun a => c a+b a,fun x => ?_,fun a ha => by simp [he _ ha,hb' _ ha]⟩
  simp only [hc x,hb x,add_mul,sum_add_distrib]

lemma Fits.sum {I : Type} [Fintype I] {p : I → Vec d → ℝ} (hp : ∀ i, Fits G k (p i)) :
    Fits G k (fun x => ∑ i, p i x) := by
  choose c hc he using hp
  refine ⟨fun a => ∑ i, c i a,fun x => ?_,fun a ha => sum_eq_zero (fun i _ => he i a ha)⟩
  simp only [fun i => hc i x,sum_mul]
  rw [sum_comm]

lemma Fits.mul_var (i : Fin d) (hf : Fits G k f) (hl : G.w i+k ≤ G.step) :
    Fits G (G.w i+k) (fun x => x i * f x) := by
  obtain ⟨c,hc,he⟩ := hf
  unfold Represents at hc
  simp_rw [hc,mul_sum]
  apply Fits.sum
  intro a
  by_cases ha : k < grade G a
  · simp only [he a ha,zero_mul,mul_zero]
    exact Fits.const _ _ _
  have h : weight G.w (a.val+Pi.single i 1) ≤ G.w i+k := by
    rw [weight_add,weight_single,mul_one]
    unfold grade at ha
    omega
  let b : Index G := ⟨_,h.trans hl⟩
  have hb : Fits G (G.w i+k) (mon b.val) := Fits.term b h
  have h₀ : Fits G (G.w i+k) (mon a.val) := Fits.term a (by omega)
  have hh := ((hb.scale ((a.val i : ℝ)+1)).add (h₀.scale (a.val i))).scale (c a)
  convert hh using 1
  funext x
  rw [mul_left_comm,shift_mon]

theorem expansion (hf : Form G k f) (hk : k ≤ G.step) : Fits G k f := by
  induction hf with
  | const r => exact Fits.const _ _ _
  | add _ _ ih ig => exact (ih hk).add (ig hk)
  | var i _ ih => exact (ih (by omega)).mul_var i hk
  | mono h _ ih =>
    obtain ⟨c,hc,he⟩ := ih (h.trans hk)
    exact ⟨c,hc,fun a ha => he _ (h.trans_lt ha)⟩

#print axioms expansion
end Cyclic.Orders.Nil.Bin
end
