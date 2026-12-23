import NetworkDefs
import ShortPivot

noncomputable section
open Finset
open scoped Classical
namespace Cyclic.Network
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {n d k : ℕ}

variable {D L M M' r : ℕ} {P : Fin k → V} {x y : V}

def Word (M : ℕ) (P : Fin k → V) (v : V) :=
  ∃ c : Vec k, Small M c ∧ v = ev P c

lemma Word.mono (h : Word M P x) (e : M ≤ M') : Word M' P x := by
  obtain ⟨c,hc,hx⟩ := h
  exact ⟨c,fun i => (hc i).trans e,hx⟩

lemma Word.add (h : Word M P x) (g : Word M' P y) : Word (M + M') P (x+y) := by
  obtain ⟨c,hc,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  refine ⟨fun i => c i + b i,fun i => (Int.natAbs_add_le _ _).trans
    (Nat.add_le_add (hc i) (hb i)),?_⟩
  simp only [ev,add_smul,sum_add_distrib]

lemma Word.neg (h : Word M P x) : Word M P (-x) := by
  obtain ⟨c,hc,rfl⟩ := h
  refine ⟨fun i => -c i,fun i => (Int.natAbs_neg _).le.trans (hc i),?_⟩
  simp only [ev,neg_smul,sum_neg_distrib]

lemma Word.scale (h : Word M P x) (hd : D ≤ L) : Word (L*M) P (D • x) := by
  obtain ⟨c,hc,rfl⟩ := h
  refine ⟨fun i => (D : ℤ) * c i,?_,?_⟩
  · intro i
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul hd (hc i)
  · simp only [ev,smul_sum,mul_smul,Nat.cast_smul_eq_nsmul]

lemma eval_sum (P : Fin k → V) (a : Vec r) (g : Fin r → Vec k) :
    ev P (fun j => ∑ i, a i * g i j) = ∑ i, a i • ev P (g i) := by
  simp only [ev,sum_smul,mul_smul,smul_sum]
  rw [sum_comm]

lemma Word.combo (a : Vec r) (ha : Small L a) (f : Fin r → V)
    (hf : ∀ i, Word M P (f i)) (hr : r ≤ n) :
    Word (n * (L*M)) P (∑ i, a i • f i) := by
  unfold Word at hf
  choose g hg he using hf
  refine ⟨fun j => ∑ i, a i * g i j,?_,?_⟩
  · intro j
    apply (Int.natAbs_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : Fin r, L * M := by
        apply sum_le_sum
        intro i _
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul (ha i) (hg i j)
      _ = r * (L*M) := by simp
      _ ≤ n * (L*M) := Nat.mul_le_mul_right _ hr
  · rw [eval_sum]
    exact sum_congr rfl (fun i _ => by rw [he i])

lemma reconstruct (P : Fin d → V) (a : Vec r) (g : Fin r → Vec d) (c : Vec d)
    (h : ∀ j, (D : ℤ) * c j = ∑ i, a i * g i j) :
    D • ev P c = ∑ i, a i • ev P (g i) := by
  rw [← eval_sum,← funext h]
  simp only [ev,smul_sum,mul_smul,Nat.cast_smul_eq_nsmul]

/-- One local minor denominator suffices for every bounded coefficient in this span. -/
theorem extend (hn : 2 ≤ n) (hd : d ≤ n) (F : Fin d → V) (P : Fin k → V)
    (S : Set (Vec d)) (hS : ∀ c ∈ S, Small (2^n) c)
    (hw : ∀ c ∈ S, Word M P (D • ev F c)) :
    ∃ l : ℕ, 0 < l ∧ l ≤ 2^(n^5) ∧ ∀ c : Vec d, Small (2^n) c →
      rat c ∈ hull S → Word (n * (2^(n^5) * M)) P ((l * D) • ev F c) := by
  obtain ⟨r,hr,g,l,hg,hl,hl',h⟩ := Short.common_minor S hn hd hS
  refine ⟨l,hl,hl',?_⟩
  intro c hc hh
  obtain ⟨a,ha,he⟩ := h c hc hh
  rw [mul_comm l D,mul_smul,reconstruct F a g c he,smul_sum]
  simp only [smul_comm D]
  exact Word.combo a ha (fun i => D • ev F (g i)) (fun i => hw _ (hg i)) (hr.trans hd)

/-- The retained unmodified vertex lists are available at no extra cost. -/
def Keeps (n : ℕ) (U : H → Fin d → V) (P : Fin k → V) (K : Finset H) :=
  ∀ z ∈ K, ∀ c : Vec d, Small (2^n) c → Word (2^n) P (ev (U z) c)

omit [AddCommGroup H] [Fintype H] in
lemma concat (U : H → Fin d → V) (K : Finset H) (n : ℕ) :
    ∃ (k : ℕ) (P : Fin k → V), k = K.card * d ∧
      (∀ i, ∃ x j, P i = U x j) ∧ Keeps n U P K := by
  let e := (Fintype.equivFin (↥K × Fin d)).symm
  let P := fun i => U (e i).1 (e i).2
  refine ⟨_,P,by rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin],
    fun i => ⟨(e i).1,(e i).2,rfl⟩,?_⟩
  intro z hz c hc
  let z' : ↥K := ⟨z,hz⟩
  let f (p : ↥K × Fin d) := if p.1 = z' then c p.2 else 0
  refine ⟨fun i => f (e i),?_,?_⟩
  · intro i
    dsimp only [f]
    split
    · exact hc _
    · simp
  · unfold ev
    change _ = ∑ i, (fun p : ↥K × Fin d => f p • U p.1 p.2) (e i)
    rw [Equiv.sum_comp e (fun p : ↥K × Fin d => f p • U p.1 p.2),Fintype.sum_prod_type,sum_comm]
    apply sum_congr rfl
    intro j _
    simp [f,ite_smul,z']

#print axioms extend
#print axioms concat

end Cyclic.Network
end
