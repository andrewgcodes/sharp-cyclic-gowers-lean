import OrdersFibrePositive

/-! Sampling a word of fibre operators, allowing repeated axes.
Freeze fresh seeds from the innermost occurrence outwards, using
the global L² estimate at each freeze. -/
noncomputable section
namespace Cyclic.Orders.Fibre
open Finset Gowers Gowers.Glue Counting
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {p d k r : ℕ} [NeZero p] {H : Type} [AddCommGroup H] [Fintype H]

variable {m : ℕ} {τ ε J L : ℝ} {D : DistFn p (d+1) → Prop}

structure Frame (p k m : ℕ) where
  i : Fin k
  ρ : DistFn p k
  seed : X p m

def replace (a : Frame p k m) (v : Word m) (x : X p k) :=
  Function.update x a.i (CyclicSampling.sample v a.seed)

/-- Compare the two arrays at each occurrence, on all Boolean paths.
The empty row is included for the geometric extension. -/
def near (b : ℝ) : List (Frame p k m) → X p k → X p k → Prop
  | [], _, _ => True
  | a::l, x, y => a.ρ x y ≤ b ∧ ∀ v : Word m,
      a.ρ (replace a v x) (replace a v y) ≤ b ∧ near b l (replace a v x) (replace a v y)

def lipFor (l : List (Frame p k m)) (c : ℝ) (F : X p k → ℝ) :=
  ∀ x y b, 0 ≤ b → near b l x y →
    (∀ i, i ∉ l.map Frame.i → x i = y i) → |F x - F y| ≤ c*b

def cost (J L τ : ℝ) := J*L + 2*L/τ

theorem empirical_fixed (a : Pass p (d+1)) (hm : 0 < m) (hτ : 0 < τ)
    (hw : 4 / (τ^2 * count m) ≤ ε^2) {F : X p (d+1) → ℝ} (hf : unit F) :
    ∃ y : X p m, err (empirical a.2.W τ a.1 y F) (op a.2.W τ a.1 F) ≤ ε^2 := by
  have h : (𝔼 y : X p m, err (empirical a.2.W τ a.1 y F) (op a.2.W τ a.1 F)) ≤ ε^2 := by
    unfold err energy
    rw [expect_comm]
    exact expect_le univ_nonempty fun x _ => (empirical_mse _ hτ hm _ hf x).trans hw
  obtain ⟨y,_,hy⟩ := exists_le_of_expect_le univ_nonempty h
  exact ⟨y,hy⟩

theorem op_err (a : Pass p (d+1)) (hτ : 0 < τ) (F G : X p (d+1) → ℝ) :
    err (op a.2.W τ a.1 F) (op a.2.W τ a.1 G) ≤ err F G := by
  simp only [err,op,← Weights.avg_sub]
  exact op_contract _ _ (fun x => F x - G x) hτ

omit [NeZero p] in
theorem read_step (a : Pass p (d+1)) (ha : Panel.Good D J L a.2)
    (hτ : 0 < τ) (hJ : 0 ≤ J) (hL : 0 ≤ L) (hm : 0 < m)
    (y : X p m) {G : X p (d+1) → ℝ} (hg : unit G)
    {l : List (Frame p (d+1) m)} (hl : lipFor l (l.length * cost J L τ) G) :
    lipFor (⟨a.1,a.2.ρ,y⟩ :: l) (((l.length:ℝ)+1) * cost J L τ)
      (empirical a.2.W τ a.1 y G) := by
  let _ := sample_nonempty hm
  intro x z b hb hn he
  let A : Frame p (d+1) m := ⟨a.1,a.2.ρ,y⟩
  let s := fun x (v : Sample m) => replace A v.val x
  rw [near] at hn
  have hh (v : Sample m) (j : Fin a.2.W.J) :
      |a.2.W.w (s x v) j - a.2.W.w (s z v) j| ≤ L*b :=
    (ha.lip _ _ _).trans (mul_le_mul_of_nonneg_left (hn.2 v.val).1 hL)
  have hr (v : Sample m) : |G (s x v) - G (s z v)| ≤ l.length * cost J L τ * b := by
    refine hl _ _ b hb (hn.2 v.val).2 ?_
    intro i hi
    by_cases e : i = a.1
    · simp [s,replace,A,e]
    · have hx := he i (by simp [hi,e])
      simp [s,replace,A,e,hx]
  have hv : unit (G ∘ s x) := fun _ => hg _
  apply le_trans (a.2.W.readout (x := x) (y := z) (s x) (s z) (g := G ∘ s z)
    hv hτ ha.count (by positivity) (by unfold cost; positivity)
    (fun j => (ha.lip x z j).trans (mul_le_mul_of_nonneg_left hn.1 hL)) hh hr)
  unfold cost
  exact le_of_eq (by ring)

theorem compress (l : List (Pass p (d+1))) (hg : good D J L l)
    (hm : 0 < m) (hτ : 0 < τ) (hε : 0 ≤ ε) (hw : 4 / (τ^2 * count m) ≤ ε^2)
    (hJ : 0 ≤ J) (hL : 0 ≤ L) {F : X p (d+1) → ℝ} (hf : unit F) :
    ∃ (q : List (Frame p (d+1) m)) (G : X p (d+1) → ℝ),
      q.map Frame.i = l.map Prod.fst ∧ (∀ a ∈ q, D a.ρ) ∧ unit G ∧
      lipFor q (q.length * cost J L τ) G ∧ err G (word τ l F) ≤ (l.length * ε)^2 := by
  induction l with
  | nil =>
    refine ⟨[],F,rfl,by simp,hf,?_,?_⟩
    · intro x y b _ _ h
      have he : x = y := funext fun i => h i (by simp)
      simp [he]
    · simp [err,energy,word]
  | cons a l ih =>
    have ha := hg a (by simp)
    obtain ⟨q,G,hq,hd,hG,hl,he⟩ := ih (fun a h => hg a (List.mem_cons_of_mem _ h))
    obtain ⟨y,hy⟩ := empirical_fixed a hm hτ hw hG
    refine ⟨⟨a.1,a.2.ρ,y⟩ :: q,empirical a.2.W τ a.1 y G,by simp [hq],?_,
      empirical_unit _ hτ _ _ hG,?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|h
      · exact ha.dist
      · exact hd u h
    · simpa only [List.length_cons,Nat.cast_add,Nat.cast_one] using
        read_step a ha hτ hJ hL hm y hG hl
    · have hmid := (op_err a hτ G (word τ l F)).trans he
      have hsum := mean_square_add
        (fun x => empirical a.2.W τ a.1 y G x - op a.2.W τ a.1 G x)
        (fun x => op a.2.W τ a.1 G x - op a.2.W τ a.1 (word τ l F) x)
        hε (by positivity) hy hmid
      simp only [sub_add_sub_cancel] at hsum
      rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ ε]
      exact hsum

#print axioms read_step
#print axioms compress
end Cyclic.Orders.Fibre
end
