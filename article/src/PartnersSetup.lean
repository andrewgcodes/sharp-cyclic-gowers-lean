import PartnersIntersection
import NetworkCompareTags
import ShortControl

/-! The single-label controls are held fixed. The common space, event
and remainder estimate change after each replacement. -/
noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners
open Counting Cube Network.Compare
set_option autoImplicit false
set_option exponentiation.threshold 1024
open Short Records
open Network (Vec Small)
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {n m b k d r : ℕ} {K R : ℝ} {B : H → H → V} {S : H → Prop}
  {W : Fin k → V} {T : H → Vec d} {P : H → Map d V} {U : H → Fin r → V}
  {A₁ A₂ A₃ : H → Forms (X d)} {Z Z' : Forms (X d)} {L : Finset V}
  {J₁ J₂ J₃ : Triple H → Map d V} {E : Triple H → Prop}

def cloud (T : H → Vec d) := values (Short.rat ∘ T)

structure Given (n : ℕ) (K : ℝ) (B : H → H → V) (S : H → Prop)
    (T : H → Vec d) (P : H → Map d V) (W : Fin k → V) : Prop where
  hn : 2 ≤ n
  hk : 2 ≤ K
  hd : d ≤ n
  hT : ∀ x, Small (2^n) (T x)
  doubling : len (cloud T + cloud T) ≤ K * len (cloud T)
  obs : Observed n K B S T P W

def residual (P : H → Map d V) (J₁ J₂ J₃ : Triple H → Map d V)
    (t : Triple H) := sumMap P t - (J₁ t + J₂ t + J₃ t)

def Estimate (m b : ℕ) (Z : Forms (X d)) (U : Fin r → V) (D : Map d V) : Prop :=
  ∀ l ≥ m, ∀ z ∈ Z.dualCoannihilator, SmallVec (2^l) z → Network.Box (2^(l^b)) U (D z)

def Piece (L : Finset V) (A : Forms (X d)) (J : Map d V) : Prop :=
  Factors J A ∧ BoundedColumns L J

structure Valid (m b : ℕ) (L : Finset V) (U : H → Fin r → V) (P : H → Map d V)
    (A₁ A₂ A₃ : H → Forms (X d)) (Z : Forms (X d)) (J₁ J₂ J₃ : Triple H → Map d V)
    (t : Triple H) : Prop where
  first : Piece L (A₁ t.1) (J₁ t)
  second : Piece L (A₂ t.2.1) (J₂ t)
  third : Piece L (A₃ t.2.2) (J₃ t)
  rem : Estimate m b Z (U (total t)) (residual P J₁ J₂ J₃ t)

structure State (n : ℕ) (K : ℝ) (m b : ℕ) (R : ℝ) (L : Finset V)
    (T : H → Vec d) (U : H → Fin r → V) (P : H → Map d V)
    (A₁ A₂ A₃ : H → Forms (X d)) (Z : Forms (X d)) (J₁ J₂ J₃ : Triple H → Map d V)
    (E : Triple H → Prop) : Prop where
  height : n^270 ≤ m
  expense : K^18 ≤ R
  mass : 1/R ≤ pr E
  common : Inexpensive (2^m) R (cloud T) Z
  c₁ : ∀ a, Inexpensive (2^m) R (cloud T) (A₁ a)
  c₂ : ∀ a, Inexpensive (2^m) R (cloud T) (A₂ a)
  c₃ : ∀ a, Inexpensive (2^m) R (cloud T) (A₃ a)
  good : ∀ t, E t → Valid m b L U P A₁ A₂ A₃ Z J₁ J₂ J₃ t

def difference (P : H → Map d V) (y : Triple H) :=
  P y.1 + P y.2.1 - (P y.2.2 + P (y.1+y.2.1-y.2.2))

def useful (E : Triple H → Prop) (y : Triple H) := ∃ a, both E (a,y)

/-- Choose before restricting the product experiment. The control is a
function of the partners alone, using zero when there is no witness. -/
theorem difference_controls (g : Given n K B S T P W)
    (hm : n^270 ≤ m) (hr : K^18 ≤ R) {p : H → V}
    (he : ∀ t, E t → Three S t ∧ Match K B p t.2.1 t.2.2) :
    ∃ D : Triple H → Forms (X d), ∀ y, Inexpensive (2^m) R (cloud T) (D y) ∧
      (useful E y → Estimate m 60 (D y) W (difference P y)) := by
  have hx : 2 ≤ R := g.hk.trans ((pow_ge g.hk (by decide)).trans hr)
  have h27 : n ≤ n^27 := Nat.le_self_pow (by decide) _
  suffices h : ∀ y, ∃ A, Inexpensive (2^m) R (cloud T) A ∧
      (useful E y → Estimate m 60 A W (difference P y)) by
    choose D hD using h
    exact ⟨D,hD⟩
  intro y
  by_cases hy : useful E y
  · obtain ⟨a,h,h'⟩ := hy
    obtain ⟨⟨_,hb,hc⟩,hs⟩ := he _ h
    obtain ⟨⟨_,hb',hc'⟩,hs'⟩ := he _ h'
    have hdif : TagsMap (n^27) (K^6) W T (difference P y) :=
      partner_difference g.hn g.obs hb hc hb' hc' hs hs' (by abel)
    obtain ⟨A,ha,hA⟩ := control (g.hn.trans h27) (g.hd.trans h27) T
      (fun x j => (g.hT x j).trans (Nat.pow_le_pow_right (by decide) h27))
      (difference P y) W (K := K^6) hdif
    rw [← pow_mul] at ha
    have hK : 1 ≤ K := one_le_two.trans g.hk
    refine ⟨A,ha.mono (Nat.pow_le_pow_right (by decide) hm)
      ((pow_le_pow_right₀ hK (by decide : 6 ≤ 18)).trans hr),?_⟩
    intro _ l hl
    apply hA l
    exact (Nat.pow_le_pow_right (lt_of_lt_of_le (by decide : 0 < 2) g.hn) (by decide : 27 ≤ 270)).trans
      (hm.trans hl)
  · exact ⟨⊥,Inexpensive.bot (one_le_two.trans hx),fun h => (hy h).elim⟩

def joined (Z : Forms (X d)) (A₂ A₃ : H → Forms (X d))
    (D : Triple H → Forms (X d)) (y : Triple H) :=
  Z ⊔ A₂ y.1 ⊔ A₃ y.2.1 ⊔ A₂ y.2.2 ⊔ A₃ (y.1 + y.2.1 - y.2.2) ⊔ D y

lemma joined_cost (h : State n K m b R L T U P A₁ A₂ A₃ Z J₁ J₂ J₃ E)
    {D : Triple H → Forms (X d)} {y : Triple H} (hd : Inexpensive (2^m) R (cloud T) (D y)) :
    Inexpensive (2^m) (R^6) (cloud T) (joined Z A₂ A₃ D y) := by
  rw [show R^6 = R*R*R*R*R*R by ring]
  exact (((((h.common.sup (h.c₂ _)).sup (h.c₃ _)).sup (h.c₂ _)).sup (h.c₃ _)).sup hd)

omit [Fintype H] in
lemma expand (M : Map d V) (z : X d) : M z = ∑ i, z i • M (Pi.single i 1) := by
  have h : z = ∑ i, z i • (Pi.single i (1 : ℚ) : X d) := by
    simp only [← Pi.single_smul, smul_eq_mul, mul_one, Finset.univ_sum_single]
  conv_lhs => rw [h, map_sum]
  simp only [map_smul]

lemma start (g : Given n K B S T P W) (hm : n^270 ≤ m) (he : 1/K^18 ≤ pr E)
    (h₁ : ∀ a, Inexpensive (2^m) (K^18) (cloud T) (A₁ a))
    (h₂ : ∀ a, Inexpensive (2^m) (K^18) (cloud T) (A₂ a))
    (h₃ : ∀ a, Inexpensive (2^m) (K^18) (cloud T) (A₃ a))
    (hs : ∀ t, E t → Split m L (U (total t)) (sumMap P t)
      (A₁ t.1) (A₂ t.2.1) (A₃ t.2.2)) :
    ∃ J₁ J₂ J₃, State n K m 5 (K^18) L T U P A₁ A₂ A₃ ⊥ J₁ J₂ J₃ E := by
  unfold Split at hs
  choose! F G J D h using hs
  have hK := one_le_two.trans g.hk
  refine ⟨F,G,J,hm,le_rfl,he,Inexpensive.bot (one_le_pow₀ hK),h₁,h₂,h₃,?_⟩
  intro t ht
  obtain ⟨heq,hf,hg,hj,f,g',j,hd⟩ := h t ht
  refine ⟨⟨hf,f⟩,⟨hg,g'⟩,⟨hj,j⟩,?_⟩
  intro l hl z _ hz
  have hnl := (Nat.le_self_pow (by decide : 270 ≠ 0) n).trans (hm.trans hl)
  rw [residual,heq,add_sub_cancel_left,expand]
  exact box_combo_bits (g.hn.trans hnl) (g.hd.trans hnl) hz
    (fun i => box_bits_mono (hd i) hl)

#print axioms difference_controls
#print axioms start

end Cyclic.Partners
end
