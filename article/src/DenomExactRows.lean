import DenomExactMixed

/-! Extracting a rational box from the derivative rows. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Exact
open Counting Cube
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {a b c d e n : ℕ} {K : ℝ}


/-- The output of Proposition 7.1 in column notation. -/
def RowCover (B : H → H → V) (K : ℝ) (n b : ℕ) : Prop :=
  ∃ d ≤ n^b, ∃ (W : Fin d → V) (S : H → Prop) (C : H → Finset V),
    size H/K^b ≤ num S ∧ (∀ h, len (C h) ≤ K^b) ∧
    ∀ h, S h → ∀ x, ∃ v ∈ C h, RBox (n^b) W (B h x - v)

/-- Proposition 7.1 is the separate arithmetic input. The power b is
uniform over groups, spaces, alphabets, n and K. -/
def Rows : Prop := ∀ a : ℕ, ∃ b : ℕ,
  ∀ (H V : Type) [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
    (n : ℕ) (K : ℝ) (S : Finset V) (B : H → H → V)
    (P : Finset (H → V)) (D : Finset V),
    2 ≤ n → 2 ≤ K → K ≤ 2^n → len S ≤ 2^n →
    len P ≤ K^a → len D ≤ K^a → normalized P → errors P ⊆ D →
    (∀ p ∈ P, spoken S a p) → (∀ h, spoken S a (B h)) → D ⊆ vocab S a →
    (∀ h, B h 0 = 0) → (∀ h, len (defects (B h)) ≤ K^a) →
    (∀ h k, ∃ p ∈ P, len (values (B h + B k - B (h+k) - p)) ≤ K^a) →
    RowCover B K n b

omit [AddCommGroup V] in
theorem common_index [Nonempty V] (C : H → Finset V) {R : ℝ} (h : ∀ i, len (C i) ≤ R) :
    ∃ (m : ℕ) (v : H → Fin m → V), (m:ℝ) ≤ R ∧
      ∀ i, ∀ x ∈ C i, ∃ j, v i j = x := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => (C i).card)
    (univ_nonempty (α := H))
  let m := (C i).card
  let v := fun (u : H) (j : Fin m) =>
    if hj : j.val < (C u).card then ((C u).equivFin.symm ⟨j.val,hj⟩).val
    else Classical.arbitrary V
  refine ⟨m,v,h i,?_⟩
  intro u x hx
  let j := (C u).equivFin ⟨x,hx⟩
  refine ⟨Fin.castLE (hi u (mem_univ u)) j,?_⟩
  simp [v,j]

omit [AddCommGroup H] in
theorem prod_mass {A S : H → Prop} [Nonempty H]
    (ha : 1/K^a ≤ pr A) (hs : 1/K^b ≤ pr S) (hk : 2 ≤ K) :
    1/K^(a+b) ≤ pr (fun z : H × H => A z.1 ∧ S z.2) := by
  have hp : 0 < K := by linarith
  rw [pr_num,num_prod,size_prod,pow_add,← div_mul_div_comm]
  rw [pr_num] at ha hs
  rw [← one_mul (1:ℝ),← div_mul_div_comm]
  exact mul_le_mul ha hs (by positivity) ((by positivity : 0 ≤ 1/K^a).trans ha)

def pairLoss (a b : ℕ) := (a+b)+(a+(b+a))+1

theorem select_pairs {A S : H → Prop} {B : H → H → V} {P : Finset (H → V)}
    {W : Fin d → V} {C T : H → Finset V} {f g : H → V}
    (hk : 2 ≤ K) (ha : size H/K^a ≤ num A) (hg : ∀ z, A z → g z = f z)
    (hs : size H/K^b ≤ num S)
    (hp : len P ≤ K^a) (hc : ∀ h, len (C h) ≤ K^b) (ht : ∀ h, len (T h) ≤ K^a)
    (hrow : ∀ h, rowEquation (deriv g h) (B h) P (T h))
    (hw : ∀ h, S h → ∀ x, ∃ v ∈ C h, RBox n W (B h x - v)) :
    ∃ (G J : H → V) (E : H × H → Prop), 1/K^(pairLoss a b) ≤ pr E ∧
      ∀ i j, E (i,j) → A i ∧ RBox n W (f i+G j+J (0-i-j)) := by
  have hpos : 0 < K := by linarith
  have hct (h) : len (C h + T h) ≤ K^(b+a) := by
    rw [pow_add]
    exact H6.sum_bound (hc h) (ht h)
  obtain ⟨m,v,hm,hv⟩ := common_index (fun h => C h + T h) hct
  let L := P ×ˢ (univ : Finset (Fin m))
  have hl : len L ≤ K^(a+(b+a)) := by
    rw [pow_add, show len L = len P * m by simp [L,len]]
    exact mul_le_mul hp hm (by positivity) (by positivity)
  let R := fun (l : (H → V) × Fin m) (u : H × H) =>
    A u.1 ∧ RBox n W (f u.1 + (-v (-u.2) l.2) + (-(g (u.1+u.2) + l.1 (u.1+u.2))))
  have hn : pr (fun j => S (-j)) = pr S := by
    simpa only [zero_sub] using pr_sub S 0
  have hu := prod_mass ((popular _ _).mpr ha)
    (S := fun j => S (-j)) (by rw [hn]; exact (popular _ _).mpr hs) hk (b := b)
  have hchoose : ∀ u : H × H, A u.1 ∧ S (-u.2) → ∃ l ∈ L, R l u := by
    rintro ⟨i,j⟩ ⟨hi,hj⟩
    obtain ⟨p,hp,t,ht,he⟩ := H6.row_choice (hrow (-j)) (i+j)
    obtain ⟨w,hw',hh⟩ := hw (-j) hj (i+j)
    obtain ⟨k,hk'⟩ := hv (-j) (w+t) (add_mem_add hw' ht)
    refine ⟨(p,k),mem_product.mpr ⟨hp,mem_univ _⟩,hi,?_⟩
    change RBox n W (f i + -v (-j) k + -(g (i+j)+p (i+j)))
    rw [hk', ← hg i hi]
    rw [Cube.deriv, add_neg_cancel_right] at he
    have he' : B (-j) (i+j) = g i - g (i+j) - (p (i+j)+t) := by
      rw [← he]
      abel
    rw [he'] at hh
    convert hh using 1
    abel
  obtain ⟨l,_,hpr⟩ := frequent R hk hl hu hchoose
  refine ⟨fun j => -v (-j) l.2,fun z => -(g (-z) + l.1 (-z)),R l,?_,?_⟩
  · exact (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by linarith : 1 ≤ K) (Nat.le_succ _))).trans hpr
  · intro i j he
    dsimp only
    rw [show -(0-i-j) = i+j by abel]
    exact he

#print axioms select_pairs

def rationalRank (a b n : ℕ) := n^b+(1+metricLength (pairLoss a b) n)
def rationalBits (a b n : ℕ) := (n^b+1)*(64*metricLength (pairLoss a b) n)+1

theorem rational_stage {A : H → Prop} {B : H → H → V} {P : Finset (H → V)}
    {T : H → Finset V} {f g : H → V}
    (hn : 2 ≤ n) (hk : 2 ≤ K) (hkn : K ≤ 2^n) (hf : len (values f) ≤ 2^n)
    (ha : size H/K^a ≤ num A) (hg : ∀ z, A z → g z = f z)
    (hp : len P ≤ K^a) (ht : ∀ h, len (T h) ≤ K^a)
    (hrow : ∀ h, rowEquation (Cube.deriv g h) (B h) P (T h))
    (hcover : RowCover B K n b) :
    ∃ (S : H → Prop) (r : ℕ) (W : Fin r → V),
      (∀ x, S x → A x) ∧ size H/K^(metricLoss (pairLoss a b)) ≤ num S ∧
      r ≤ rationalRank a b n ∧ ∀ x, S x → RBox (rationalBits a b n) W (f x) := by
  obtain ⟨d,hd,W,S,C,hs,hc,hw⟩ := hcover
  obtain ⟨G,J,E,he,hm⟩ := select_pairs hk ha hg hs hp hc ht hrow hw
  obtain ⟨S',r,W',hS,hs',hr,hw'⟩ := mixed_box A f G J E W (n^b)
    (show 1 ≤ pairLoss a b by unfold pairLoss; omega) hn hk hkn hf he hm
  exact ⟨S',r,W',hS,hs',hr.trans (Nat.add_le_add_right hd _),hw'⟩

#print axioms rational_stage

end Cyclic.Denom.Exact
end
