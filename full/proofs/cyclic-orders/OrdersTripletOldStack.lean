import OrdersTripletSumTest

/-! A four-prefix observation uses the original two
positive and two negative signs. The common reference value
cancels even when some prefix arguments coincide. -/
noncomputable section
namespace Cyclic.Orders.Joint.Triplet
open Finset
open Sharp (eps)
open Cube (pr)
open Ordered (Idx Row slice D)
open Coefficients (chain tag)
open NearFour (Vec Formal)
open NearFour.Exact.Spectral (boxBalls)
open Denom.Exact (IBox)
open Stencil (boxes)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n e d r j b l k s m : ℕ} [NeZero p] {W : Vec d} {U : Vec r}
open Tests (Ask Value)
open Menu (eval cost)
variable {f : ZMod p → Grid p} {a z : ZMod p} {t u : ℕ}
open Drop (Trio total)
open Tests (First Second Match Good)
variable {A C g : ℕ}
variable {L J H B N : ℕ}
open NearFour (TripleTest AxisFamily)
open NearFour.PairProof (SplitEvent Tags)
open Rect (Box Samples fixBox)
variable {F : Board n e W f} {G : Prepared j L J H C F} {x : ZMod p}
open NearFour.PairProof (Included Surface leg Slot)
variable {V : ZMod p → Vec G.R} {P : Panel G B V}
open Stencil (mix mix_eval mix_length mix_valid)
variable {U : Vec (combined G.R)} {R : Base P U x} (M : Model R)
open NearFour.Formal (Valid)
open NearFour.Three (box_neg)
variable {y y' : ZMod p}
open NearFour.Slope (alt4)
variable {q : Trio (ZMod p)} {φ : Grid p}

section
def signs : Fin 4 → ℤ := ![1,1,-1,-1]
def entries (q : Trio (ZMod p)) : Fin 4 → ZMod p :=
  ![q.1,q.2.1,q.2.2,q.1+q.2.1-q.2.2]

lemma small_signs (i : Fin 4) : (signs i).natAbs ≤ 1 := by fin_cases i <;> decide

lemma expand4 (w : Fin 4 → ℝ) :
    eval w signs = w 0 + w 1 - w 2 - w 3 := by
  simp [eval,Fin.sum_univ_succ,signs]
  ring

omit [NeZero p] in
lemma erase (φ : Grid p) (q : Trio (ZMod p)) (z y y' : ZMod p) :
    eval (fun i => diffInput φ (entries q i) z y y') signs =
      alt4 (fun a => point φ a y - point φ a y') q := by
  rw [expand4]
  simp [entries,diffInput,star,alt4]
  ring

omit [NeZero p] in
lemma diff_card (a b c d y y' : ZMod p) (h : a+b=c+d)
    (F : Stack.Family n W e (Stack.uncurryRow φ)) (hi : F.id a b = F.id c d)
    (hy : F.label a b y = F.label a b y') (hy' : F.label c d y = F.label c d y') :
    IBox (n+e+2) W
      ((point φ a y - point φ a y') + (point φ b y - point φ b y') -
        (point φ c y - point φ c y') - (point φ d y - point φ d y')) := by
  have h₁ := (F.defect a b y).sub (F.defect a b y')
  have h₂ := (F.defect c d y).sub (F.defect c d y')
  rw [h,hi,hy,sub_sub_sub_cancel_right] at h₁
  rw [hy',sub_sub_sub_cancel_right] at h₂
  convert h₁.sub h₂ using 1
  unfold point Stack.uncurryRow
  ring

#print axioms expand4
#print axioms erase
#print axioms diff_card
end

/-! For one fixed scalar table, the equality of
two defect indices gives a horizontal label chosen without any
knowledge of the subsequently tested first index. -/
section
def Matched (c : ZMod p → ZMod p → Idx n) (q : Trio (ZMod p)) :=
  c q.1 q.2.1 = c q.2.2 (q.1+q.2.1-q.2.2)

omit [NeZero p] in
theorem scalar_key (hn : 2 ≤ n) (he : e ≤ n) (hh : chain (boxBalls e W) 2 n φ) :
    ∃ c : ZMod p → ZMod p → Idx n, ∀ q, Matched c q →
      ∃ v : ZMod p → Idx (n+n), ∀ y y', v y = v y' →
        ∀ z, IBox (4*n) W (eval (fun i => diffInput φ (entries q i) z y y') signs) := by
  obtain ⟨F⟩ := Stack.family hh
  refine ⟨F.id,?_⟩
  rintro ⟨a,b,c⟩ hx
  let d := a+b-c
  have hσ : Fintype.card (Idx n × Idx n) = 2^(n+n) := by
    simp only [Idx,Fintype.card_prod,Fintype.card_fin,pow_add]
  let σ := Fintype.equivFinOfCardEq hσ
  refine ⟨fun y => σ (F.label a b y,F.label c d y),?_⟩
  intro y y' hy z
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (σ.injective hy)
  rw [erase]
  exact (diff_card a b c d y y' (by unfold d;abel) F hx h₁ h₂).mono (by omega)

#print axioms scalar_key
end

/-! One collision controls all frozen rows and
prototypes. The resulting horizontal tag is shared by every
first index used in a four-prefix comparison. -/
section
variable (G)

theorem stack_key (hn : 2 ≤ n) (he : e ≤ n) :
    ∃ c : ZMod p → ZMod p → Idx (n*j+n*j), ∀ q, Matched c q →
      ∃ v : ZMod p → Idx ((n+n)*j+(n+n)*j),
        ∀ y y', v y = v y' → OnStack G (entries q) signs y y' := by
  choose c hc using fun i => scalar_key hn he (F.row (G.first.a i))
  choose c' hc' using fun i => scalar_key hn he (F.reg (G.first.c i))
  have h (l : ℕ) : Fintype.card ((Fin j → Idx l) × (Fin j → Idx l)) = 2^(l*j+l*j) := by
    simp only [Idx,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,pow_mul,pow_add]
  let σ := Fintype.equivFinOfCardEq (h n)
  refine ⟨fun a b => σ (fun i => c i a b,fun i => c' i a b),?_⟩
  intro q hq
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (σ.injective hq)
  choose v hv using fun i => hc i q (congrFun h₁ i)
  choose v' hv' using fun i => hc' i q (congrFun h₂ i)
  let τ := Fintype.equivFinOfCardEq (h (n+n))
  refine ⟨fun y => τ (fun i => v i y,fun i => v' i y),?_⟩
  intro y y' hy i
  obtain ⟨h₃,h₄⟩ := Prod.mk.inj (τ.injective hy)
  exact ⟨hv i y y' (congrFun h₃ i) G.z,hv' i y y' (congrFun h₄ i) G.z⟩

#print axioms stack_key
end

end Cyclic.Orders.Joint.Triplet
end
