import OrdersDropMetricLastBottom

noncomputable section
namespace Cyclic.Orders.Drop.Metric.Last
open Finset Sharp Cube Ordered Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {n t d e L l : ℕ} {S : H → Prop} {f : H → V} {B : Balls V}
  {P : Fin e → V} {A : Finset V}
variable {m c : ℕ} {F : Row (m+1) H V}

omit [Module ℚ V] [AddCommGroup H] [AddCommGroup V] in
lemma sources (hs : symbols (fun _ => True) F ≤ 2^L) (he : e ≤ L) (P : Fin e → V) :
    ∃ A : Finset V, A.card ≤ 2^(L+1) ∧ (∀ x, F x ∈ A) ∧ (∀ i, P i ∈ A) ∧
      ∀ y ∈ A, source (fun _ => True) F P y := by
  let A := univ.image F ∪ univ.image P
  have hF : (univ.image F).card ≤ 2^L := by simpa [symbols] using hs
  have hp : (univ.image P).card ≤ 2^L :=
    card_image_le.trans (by rw [card_univ,Fintype.card_fin]; exact he.trans Nat.lt_two_pow_self.le)
  refine ⟨A,(card_union_le _ _).trans ((Nat.add_le_add hF hp).trans_eq (by ring)),
    fun x => mem_union_left _ (mem_image_of_mem _ (mem_univ x)),
    fun i => mem_union_right _ (mem_image_of_mem _ (mem_univ i)),?_⟩
  intro y hy
  rcases mem_union.mp hy with h|h
  · obtain ⟨x,_,rfl⟩ := mem_image.mp h
    exact Or.inl ⟨x,trivial,rfl⟩
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact Or.inr ⟨i,rfl⟩

omit [Fintype H] [AddCommGroup H] in
lemma recover {P : Fin d → V} {U : Fin e → V} {Q : Row (m+1) H V} (hA : A.Nonempty)
    (ha : ∀ y ∈ A, source (fun _ => True) F P y) (hl : 2 ≤ L)
    (he : e ≤ L) (hu : ∀ i, Uses L A (U i))
    (hx : ∀ z, Thick B t (RBox L U) (F z-Q z)) :
    ∃ (a : ℕ) (W : Fin a → V), a ≤ L^5 ∧ (∀ i, source (fun _ => True) F P (W i)) ∧
      ∀ z, Thick B t (RBox (L^5) W) (F z-Q z) := by
  choose Y hy hY using fun i => (hu i).pad hA
  refine ⟨e*L,flatten Y,(Nat.mul_le_mul_right L he).trans ?_,
    fun _ => ha _ (hy _ _),fun z => (hx z).mono le_rfl (fun x h => ?_)⟩
  · rw [←sq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  · obtain ⟨v,hv,hq⟩ := Network.RankBound.realize h
    rw [← hq,Network.RankBound.read,Fintype.linearCombination_apply]
    exact Short.box_combo_bits hl he hv (f:=U) (fun i => (hY i).flatten i)

def alphabetBits (L : ℕ) := L+1 + inflate L
def stage (m L : ℕ) :=
  let J := alphabetBits L
  J + (J+1)^17 + (J+1)*(outer m*L)
def out (b c : ℕ) := b + b^c + 1 + (b^c*(b + b^c + 1)+b^c) + (b^c+1)*b

lemma stage_growth (m : ℕ) : Growth (stage m) := by
  have h := Growth.base
  have one := Growth.const 1
  have j := (h.add one).add inflate_growth
  exact (j.add ((j.add one).pow 17)).add ((j.add one).mul ((Growth.const (outer m)).mul h))

lemma out_growth (m c : ℕ) : Growth (fun L => (out (stage m L) c)^5) := by
  have b := stage_growth m
  have u := b.pow c
  have one := Growth.const 1
  have v := (b.add u).add one
  exact ((v.add ((u.mul v).add u)).add ((u.add one).mul b)).pow 5

lemma bridge (hn : 2 ≤ n) (hl : n ≤ L) (he : e ≤ L) (hB : Short.Lift.Stable B)
    (ha : A.card ≤ 2^(L+1)) (hp : ∀ i, P i ∈ A) (hx : ∀ x, F x ∈ A)
    (hf : chain (combined B t L P) (m+1) n F) :
    let b := stage m L
    ∃ (G : Tab m 0 H V) (D : Finset V),
      outer m*n ≤ b ∧ L ≤ b ∧ D.card ≤ 2^b ∧ (∀ p x z, G p x z ∈ D) ∧
      (∀ i, P i ∈ D) ∧ (∀ y ∈ D, Uses b A y) ∧
      Coefficients.Table m 0 (outer m*n) b (Thick B (b*t) (RBox b P)) G ∧
      Err m 0 (outer m*n) (Thick B (b*t) (RBox b P)) (snocTable F - G) := by
  obtain ⟨G,hG,hu,hr⟩ := replace hn hl he hB ha hp hx hf
  let J := alphabetBits L
  let b := stage m L
  have hj : J = L+1 + inflate L := rfl
  have hb : J + (J+1)^17 + (J+1)*(outer m*L) = b := rfl
  have hj' : 2 ≤ J := by omega
  obtain ⟨S,hs,hS⟩ := Uses.alphabet hj' (ha.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  let D := S.filter (Uses J A)
  have hd (x) (h : Uses J A x) : x ∈ D := mem_filter.mpr ⟨hS x h,h⟩
  have hm : (inflate L+1)*(outer m*n) ≤ b :=
    (Nat.mul_le_mul (show inflate L+1 ≤ J+1 by omega)
      (Nat.mul_le_mul_left _ hl)).trans (by omega)
  rw [add_mul (inflate L),one_mul] at hm
  have hco : ∀ x, (combined B (inflate L*t) (inflate L) P).near (outer m*n) x →
      Thick B (b*t) (RBox b P) x := by
    intro x h
    refine (from_combined h).mono ?_ (fun _ h => h.mono (by rw [add_mul (inflate L),one_mul]; omega))
    rw [← mul_assoc,mul_comm (outer m*n)]
    exact Nat.mul_le_mul_right _ (by omega)
  refine ⟨G,D,by change _ ≤ b; omega,by change _ ≤ b; omega,
    (card_filter_le _ _).trans (hs.trans (Nat.pow_le_pow_right (by decide) (show (J+1)^17 ≤ b by omega))),
    fun p x z => hd _ ((hu p x z).mono (by omega)),
    fun i => hd _ (Uses.of_mem (by omega) (hp i)),
    fun _ h => ((mem_filter.mp h).2).mono (show J ≤ b by omega),
    hG.mono le_rfl ?_ hco,hr.mono le_rfl hco⟩
  rw [mul_comm]
  change _ ≤ b
  omega

end Cyclic.Orders.Drop.Metric.Last
end
