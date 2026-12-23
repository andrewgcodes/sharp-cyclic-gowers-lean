import DenomScalarAnchors

/-! Cover the rich base points by models of the integer observation,
then transfer each model to a short rational box. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace Cyclic.Denom.Scalar
open Counting Cube Exact
set_option autoImplicit false

variable {V : Type} [AddCommGroup V]
variable {ι : Type} [Fintype ι]
variable {a b d k l n r : ℕ}

variable {H : Type} [AddCommGroup H] [Fintype H] {K : ℝ} {C : ℕ}

def IntegerExact (C : ℕ) : Prop :=
  ∀ (H : Type) [AddCommGroup H] [Fintype H]
    (A : H → Prop) (f : H → ℤ) (n : ℕ) (K : ℝ),
    2 ≤ n → 2 ≤ K → K ≤ 2^n → Cyclic.symbols A f ≤ 2^n →
    size H^4/K ≤ cubeCount A f → Result A (fun x => (f x:ℚ)) K C (n^C) (n^C)

omit [AddCommGroup H] in
theorem comp_symbols {X Y : Type} (A : H → Prop) (f : H → X) (g : X → Y) :
    Cyclic.symbols A (fun x => g (f x)) ≤ Cyclic.symbols A f := by
  unfold Cyclic.symbols
  rw [← Function.comp_def g f,← image_image]
  exact card_image_le

theorem integer_exact (rows : Rows) : ∃ C, IntegerExact C := by
  obtain ⟨C,h⟩ := exact_result rows
  refine ⟨C,?_⟩
  intro H _ _ A f n K hn hk hkn hs hc
  apply h H ℚ A (fun x => (f x:ℚ)) n K hn hk hkn
    ((comp_symbols A f (fun i => (i:ℚ))).trans hs)
  apply hc.trans
  apply num_mono
  rintro ⟨x,a,b,c⟩ ⟨ha,hf⟩
  refine ⟨ha,?_⟩
  simp only [cubeZero,Cube.deriv] at hf ⊢
  exact_mod_cast hf

def rank (C n : ℕ) := 2+(n*512)^C
def countLoss (C : ℕ) := 512*C+1

def obs (φ : Character V) (q : H → V) (n d r : ℕ) (x : H) :=
  code φ (period (scaleBits n d (r^5) (r+1))) (q x)

omit [AddCommGroup H] in
theorem obs_symbols {φ : Character V} {q : H → V} {S : Finset V}
    {A : H → Prop} (h : ∀ x, A x → q x ∈ S) :
    Cyclic.symbols A (obs φ q n d r) ≤ S.card := by
  let f := code φ (period (scaleBits n d (r^5) (r+1)))
  apply le_trans _ (show (S.image f).card ≤ S.card from card_image_le)
  apply card_le_card
  intro y hy
  simp only [mem_image] at hy
  obtain ⟨x,hx,rfl⟩ := hy
  exact mem_image_of_mem f (h x (mem_filter.mp hx).2)

theorem cover_rich (hex : IntegerExact C) {S : Finset V}
    (q : H → V) (A : H → Prop) (ha : ∀ x, A x → q x ∈ S) (hs : S.card ≤ 2^n)
    (hn : 2 ≤ n) (hk : 2 ≤ K) (hkn : K ≤ 2^n)
    {φ : Character V} {P : Fin d → V} (hc : Detects φ S P n (rank C n)) (v : ℤ) :
    ∃ Y : Finset (Fin (d+rank C n) → V), len Y ≤ K^(countLoss C) ∧
      pr (fun x => (A x ∧ rich (obs φ q n d (rank C n)) v K x) ∧
        ∀ W ∈ Y, ¬ RBox (modelBits n d (rank C n)) W (q x)) ≤ 1/K^16 := by
  let r := rank C n
  let f := obs φ q n d r
  let B := fun x => A x ∧ rich f v K x
  let hit := fun (x : H) (W : Fin (d+r) → V) => RBox (modelBits n d r) W (q x)
  have hp : 0 < K := by linarith
  have hstep (U : H → Prop) (hu : ∀ x, U x → B x) (hU : size H/K^16 < num U) :
      ∃ W, True ∧ size H/K^(512*C) ≤ num (fun x => U x ∧ hit x W) := by
    have he := rich_count f v hk (fun x hx => (hu x hx).2) hU.le
    obtain ⟨hn',hm,ht,hl⟩ := lift_scale (by decide : 1 ≤ 512) hn hk hkn
    have hsym : Cyclic.symbols U f ≤ 2^(n*512) :=
      (obs_symbols (fun x hx => ha x (hu x hx).1)).trans
        (hs.trans (Nat.pow_le_pow_right (by decide) hn'))
    obtain ⟨e,hh,Z,T,hT,hZ⟩ := hex H U f (n*512) (K^512) hm ht hl hsym he
    have hr : (n*512)^C ≤ r := Nat.le_add_left _ _
    obtain ⟨W,hW⟩ := transfer_model (show 2 ≤ r from Nat.le_add_right _ _)
      hc q T (fun x hx => ha x (hu x (hZ x hx).1).1) (hh.trans hr)
      (U := Z) (fun x hx => (hZ x hx).2.mono hr)
    rw [← pow_mul] at hT
    refine ⟨W,trivial,hT.trans ?_⟩
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨(hZ x hx).1,hW x hx⟩
  obtain ⟨Y,hy,_,ht⟩ := greedy_cover B hit (fun _ => True) (size H/K^16) (K^(512*C))
    (div_nonneg (size_nonneg _) (by positivity)) (by positivity) hstep
  refine ⟨Y,hy.trans ?_,?_⟩
  · rw [countLoss,pow_succ]
    have hm := one_le_pow₀ (by linarith : 1 ≤ K) (n := 512*C)
    linarith only [hm,mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ K^(512*C))]
  · rw [pr_le,div_mul_eq_mul_div,one_mul]
    exact ht

#print axioms cover_rich
end Cyclic.Denom.Scalar
end
