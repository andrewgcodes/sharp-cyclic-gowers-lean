import OrdersPartnersAlphabetBasic

noncomputable section
namespace Cyclic.Orders.Agreement.Alphabet
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open scoped Pointwise
open Coefficients Denom.Exact Counting
open Cube (defect values pr)
variable {X H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {t n m a b d r j k c : ℕ} {B : Balls V} {A D : Finset V} {P : Fin d → V}

def u (m : ℕ) := (1 + m^208000)*2 + 64*m^208000 + 1

lemma growth_u : Growth u :=
  let g := Growth.base.pow 208000
  ((((Growth.const 1).add g).mul (Growth.const 2)).add ((Growth.const 64).mul g)).add (Growth.const 1)

lemma popular (B : Balls V) (f : H → V) (hn : 2 ≤ n) (hm : n ≤ m)
    (hd : D.card ≤ 2^n) (hf : ∀ x, f x ∈ A) (ha : A.card ≤ 2^m)
    (h : ∀ x y, ∃ z ∈ D, B.near t (defect f x y - z)) :
    ∃ S : Finset H, S.Nonempty ∧ Fintype.card H ≤ 2^(288308*n) * S.card ∧
      ∃ d ≤ u m, ∃ P : Fin d → V, (∀ i, P i ∈ A) ∧
        ∀ x ∈ S, Fits B t (u m) P (f x) := by
  let K := (2:ℝ)^n
  have hk : 2 ≤ K := le_self_pow₀ (by norm_num) (by omega)
  have hk0 : 0 < K := by linarith
  have hkn : K ≤ 2^m := pow_le_pow_right₀ (by norm_num) hm
  let E (z : V) (x : H × H) := B.near t (defect f x.1 x.2 - z)
  have hpr : 1/(1:ℝ) ≤ pr (fun x => ∃ z ∈ D, E z x) := by
    rw [div_one,← Cube.pr_true (H × H)]
    exact Cube.pr_mono fun x _ => h _ _
  obtain ⟨z,_,hz⟩ := Cube.pr_claim _ E hk0 (by unfold Cube.len; exact_mod_cast hd : Cube.len D ≤ (2:ℝ)^n)
    (by norm_num) hpr
  rw [one_mul,Cube.le_pr,size_prod,← sq] at hz
  let J := fun x => -f (-x) - z
  let P : Fin 0 → V := Fin.elim0
  let G := combined B t 0 P
  have hh (i j : H) (hij : E z (i,j)) :
      True ∧ G.near 1 (f i + f j + J (0-i-j)) := by
    refine ⟨trivial,to_combined (B := B) (P := P) (t := t) (b := 0)
      ⟨0,RBox.zero _ _,?_⟩⟩
    rw [sub_zero]
    change B.near t (f i + f j + (-f (-(0-i-j)) - z))
    rw [show -(0-i-j) = i+j by abel]
    convert (show B.near t (f i + f j - f (i+j) - z) from hij) using 1
    abel
  have hmix := metric_mixed G (fun _ => True) f f J 0 (E z) (1/K) (one_div_pos.mpr hk0) hz hh
  have hk4 : 2 ≤ K^4 := hk.trans (le_self_pow₀ (by linarith) (by decide))
  have heq : max 2 (1/(1/K)^4) = K^4 := by
    rw [one_div, one_div, inv_pow, inv_inv, max_eq_right hk4]
  dsimp only at hmix
  rw [heq] at hmix
  obtain ⟨S,x,T,Q,_,hS,hx,hQ,hT,ht,hs⟩ := hmix
  have hsizes : symbols (fun _ => True) f = (values f).card := by simp [symbols,values]
  rw [hsizes] at hQ
  have hpos := card_pos.mpr (show (values f).Nonempty from ⟨_,Cube.value_mem f 0⟩)
  have hcard : (values f).card ≤ 2^m :=
    (card_le_card (image_subset_iff.mpr (fun i _ => hf i))).trans ha
  have hq : Q ≤ m^208000 := Nat.cast_le (α := ℝ) |>.mp
    (hQ.trans (Short.Individual.metric_length (hn.trans hm) hk hkn hpos (by exact_mod_cast hcard)))
  obtain ⟨Y,hy,hY⟩ := span_sources (P := P) hx ht
  refine ⟨univ.filter S,⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩,?_,_,?_,flatten Y,?_,?_⟩
  · have hexp : Real.exp (-(72077 * Real.log (K^4))) = ((2:ℝ)^(288308*n))⁻¹ := by
      rw [Real.exp_neg,show (72077:ℝ) = (↑(72077:ℕ) : ℝ) by norm_num,
        Real.exp_nat_mul,Real.exp_log (by positivity),← pow_mul]
      unfold K
      rw [← pow_mul]
      congr 2
      omega
    rw [hexp,inv_mul_eq_div,div_le_iff₀ (by positivity),mul_comm (num S)] at hS
    unfold Counting.num Counting.size at hS
    exact_mod_cast hS
  · unfold u; omega
  · intro i
    rcases hy (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 with ⟨w,_,hw⟩|⟨j,_⟩
    · unfold flatten; rw [← hw]; exact hf w
    · exact Fin.elim0 j
  intro y hy'
  exact (spans_near (hs y (mem_filter.mp hy').2)).mono
    (Nat.mul_le_mul_right _ (by unfold u; omega))
    (fun _ h' => (signed_subst hY h').mono (by unfold u; omega))
#print axioms popular

lemma single (B : Balls V) (f : H → V) (hn : 2 ≤ n) (hm : n ≤ m)
    (hd : D.card ≤ 2^n) (hf : ∀ x, f x ∈ A) (ha : A.card ≤ 2^m)
    (h : ∀ x y, ∃ z ∈ D, B.near t (defect f x y - z)) :
    ∃ d ≤ u m, ∃ P : Fin d → V, (∀ i, P i ∈ A) ∧
      Tags (2^(288310*n)) (Fits B t ((u m+1)*4) P) f := by
  obtain ⟨S,hs,hc,d,hd',P,hP,hf'⟩ := popular B f hn hm hd hf ha h
  have hcov : ((univ + S).card : ℝ) ≤ 2^(288308*n) * (S.card : ℝ) := by
    exact_mod_cast ((card_le_univ _).trans hc)
  obtain ⟨F,_,hF,hcover⟩ := Finset.ruzsa_covering_add hs hcov
  have hF' : F.card ≤ 2^(288308*n) := by exact_mod_cast hF
  refine ⟨d,hd',P,hP,F.image f + (D-D),?_,?_⟩
  · refine card_add_le.trans ((Nat.mul_le_mul (card_image_le.trans hF')
      (card_sub_le.trans (Nat.mul_le_mul hd hd))).trans ?_)
    rw [← pow_add,← pow_add,show 288308*n+(n+n) = 288310*n by omega]
  intro x
  obtain ⟨a,ha',w,hw,hw'⟩ := mem_add.mp (hcover (mem_univ x))
  obtain ⟨b,hb,c,hc,rfl⟩ := mem_sub.mp hw
  have he : x+c = a+b := by rw [← hw']; abel
  obtain ⟨y,hy,he₁⟩ := h x c
  obtain ⟨z,hz,he₂⟩ := h a b
  refine ⟨f a + (y-z),add_mem_add (mem_image_of_mem f ha') (sub_mem_sub hy hz),?_⟩
  let W := combined B (u m*t) (u m) P
  have hu : 1 ≤ u m := by unfold u; omega
  have h₁ := W.minus (hf' b hb).small (hf' c hc).small
  have h₂ := W.minus (fits_near he₁ hu P).small (fits_near he₂ hu P).small
  apply fits_large
  convert W.triangle h₁ h₂ using 1
  rw [defect,defect,he]
  abel

theorem one : Statement 1 := by
  obtain ⟨c,hc⟩ := (growth_u.add (Growth.const 1)).mul (Growth.const 4)
  let C := 288310 + c
  refine ⟨C,by unfold C; omega,?_⟩
  intro n m t hn hm H V _ _ _ _ B _ D hd A ha f hf h
  let g := fun x : H => f (fun _ => x)
  have he (x : Fin 1 → H) : g (x 0) = f x :=
    congrArg f (funext fun i => congrArg x (Subsingleton.elim 0 i))
  have he' (x : H) : Function.update (0 : Fin 1 → H) 0 x = fun _ => x := by
    funext i
    rw [Subsingleton.elim i 0,Function.update_self]
  have hh (a b : H) : ∃ z ∈ D, B.near t (defect g a b-z) := by
    simpa only [he',g] using h 0 0 a b
  obtain ⟨d,hd',P,hP,S,hs,hS⟩ := single B g hn hm hd (fun _ => hf _) ha hh
  have hu : (u m+1)*4 ≤ m^C :=
    (hc m (hn.trans hm)).trans (Nat.pow_le_pow_right (by omega) (by unfold C; omega))
  apply pad hf hP (hd'.trans (by omega)) _ hu
    (show 2^(288310*n) ≤ 2^(C*n) from Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right n (Nat.le_add_right _ _)))
  exact ⟨S,hs,fun x => he x ▸ hS (x 0)⟩

#print axioms one
end Cyclic.Orders.Agreement.Alphabet
end
