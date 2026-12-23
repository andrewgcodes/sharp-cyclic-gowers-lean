import OrdersFibreAxis

/-! A symmetric word of length 2^s-1 covering all s axes. Each new
operator is chosen against the actual output of the earlier word. -/
noncomputable section
namespace Cyclic.Orders.Fibre
open Finset Gowers Gowers.Glue Counting
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {p d k r : ℕ} [NeZero p] {H : Type} [AddCommGroup H] [Fintype H]

variable {n C : ℕ} {τ γ J L : ℝ}
abbrev Pass (p k : ℕ) := Fin k × Panel p k

def word (τ : ℝ) (l : List (Pass p k)) (F : X p k → ℝ) :=
  l.foldr (fun a => op a.2.W τ a.1) F

def good (D : DistFn p k → Prop) (J L : ℝ) (l : List (Pass p k)) :=
  ∀ a ∈ l, Panel.Good D J L a.2

lemma word_append (τ : ℝ) (l l' : List (Pass p k)) (F : X p k → ℝ) :
    word τ (l ++ l') F = word τ l (word τ l' F) := by simp [word]

lemma word_unit (l : List (Pass p k)) (hτ : 0 < τ) {F : X p k → ℝ} (hF : unit F) :
    unit (word τ l F) := by
  induction l with
  | nil => exact hF
  | cons a l ih => exact op_unit a.2.W hτ a.1 ih

def symmetricWord (τ : ℝ) (l : List (Pass p k)) : Prop :=
  ∀ F G, ip F (word τ l G) = ip G (word τ l F)

lemma word_step (l : List (Pass p (d+1))) (a : Pass p (d+1)) (hs : symmetricWord τ l)
    (F G : X p (d+1) → ℝ) :
    ip F (word τ (l ++ a :: l) G) = ip (word τ l F) (op a.2.W τ a.1 (word τ l G)) := by
  rw [word_append,hs,ip_comm]
  rfl

lemma symmetric_step (l : List (Pass p (d+1))) (a : Pass p (d+1)) (hs : symmetricWord τ l) :
    symmetricWord τ (l ++ a :: l) := by
  intro F G
  rw [word_step l a hs,word_step l a hs,op_symmetric]

lemma gain_pos (C : ℕ) : 1 ≤ gain C := by unfold gain; omega

def stage (C n j : ℕ) := n * gain C ^ j

lemma stage_mono {j s : ℕ} (h : j ≤ s) : stage C n j ≤ stage C n s :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (gain_pos _) h)

lemma stage_ge (C n j : ℕ) : n ≤ stage C n j := by
  simpa [stage] using stage_mono (C := C) (n := n) (Nat.zero_le j)

lemma stage_succ (C n j : ℕ) : stage C n (j+1) = stage C n j * gain C := by
  rw [stage,stage,pow_succ,Nat.mul_assoc]

variable {D : DistFn p (d+1) → Prop}

theorem symmetric_sweep (I : List (Fin (d+1))) (hn : 1 ≤ n) {h : d ≤ r}
    (hD : ∀ j < I.length, AxisInput h D C (stage C n j))
    (hp : ∀ j < I.length, collisionOK p r (stage C n j))
    (hγ : 0 ≤ γ) (hsmall : γ ≤ bit (stage C n I.length)) (hτ : 0 < τ)
    (hJ : J*τ ≤ γ^2/4) (hpart : Partitions D (γ/2) J L)
    {f : ZMod p → ℝ} (hf : unit f) (hc : bit n ≤ energy (S (d := d+1) f)) :
    ∃ l : List (Pass p (d+1)), l.length + 1 = 2^I.length ∧
      (∀ i ∈ I, i ∈ l.map Prod.fst) ∧ good D J L l ∧ symmetricWord τ l ∧
      bit (stage C n I.length) ≤ ip (S f) (word τ l (S f)) := by
  induction I with
  | nil =>
    refine ⟨[],rfl,by simp,by simp [good],fun F G => ip_comm F G,?_⟩
    simpa [stage,word,ip_self] using hc
  | cons i I ih =>
    rw [List.length_cons] at hsmall hD hp ⊢
    obtain ⟨l,hlen,hmem,hgood,hs,hl⟩ := ih
      (fun j hj => hD j (by omega)) (fun j hj => hp j (by omega))
      (hsmall.trans (bit_mono (stage_mono (Nat.le_succ _))))
    have hstep : γ ≤ bit (stage C n I.length * (C+9)) := by
      apply hsmall.trans
      apply bit_mono
      rw [stage_succ,gain,← Nat.mul_assoc]
      omega
    obtain ⟨P,hP,hp'⟩ := one_axis hf (word_unit l hτ (S_unit hf)) i
      (hD I.length (by omega)) (hp I.length (by omega)) (hn.trans (stage_ge _ _ _))
      hl hγ hstep hτ hJ hpart
    refine ⟨l ++ (i,P) :: l,?_,?_,?_,symmetric_step l _ hs,?_⟩
    · rw [List.length_append,List.length_cons,pow_succ]; omega
    · intro j hj
      rcases List.mem_cons.mp hj with hji|hj'
      · simp [hji]
      · simp [hmem j hj']
    · intro a ha
      rcases List.mem_append.mp ha with h₁|h₂
      · exact hgood a h₁
      · rcases List.mem_cons.mp h₂ with rfl|ha'
        · exact hP
        · exact hgood a ha'
    · rw [word_step l _ hs,stage_succ]
      exact hp'

theorem positive (hn : 1 ≤ n) {h : d ≤ r}
    (hD : ∀ j < d+1, AxisInput h D C (stage C n j))
    (hp : ∀ j < d+1, collisionOK p r (stage C n j))
    (hγ : 0 ≤ γ) (hsmall : γ ≤ bit (stage C n (d+1))) (hτ : 0 < τ)
    (hJ : J*τ ≤ γ^2/4) (hpart : Partitions D (γ/2) J L)
    {f : ZMod p → ℝ} (hf : unit f) (hc : bit n ≤ energy (S (d := d+1) f)) :
    ∃ l : List (Pass p (d+1)), l.length + 1 = 2^(d+1) ∧
      (∀ i, i ∈ l.map Prod.fst) ∧ good D J L l ∧
      bit (stage C n (d+1)) ≤ ip (S f) (word τ l (S f)) := by
  obtain ⟨l,hlen,hmem,hgood,_,hl⟩ := symmetric_sweep (List.finRange (d+1)) hn
    (by simpa using hD) (by simpa using hp) hγ (by simpa using hsmall) hτ hJ hpart hf hc
  simp only [List.length_finRange] at hlen hl
  exact ⟨l,hlen,fun i => hmem i (by simp),hgood,hl⟩

#print axioms symmetric_sweep
#print axioms positive
end Cyclic.Orders.Fibre
end
