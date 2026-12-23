import OrdersMomentsProjection
import OrdersShortAgreement

/-! Choose a short word for each generator occurrence before freezing a
split. There are only arity-dependent many possible argument positions. -/
noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Cube Nil
open scoped Classical BigOperators
set_option autoImplicit false

namespace Reduce
open Moments (Row)
variable {e k d L : ℕ} {H I : Type} [AddCommGroup H] [Fintype I]

abbrev Arguments (e k : ℕ) := ↥(forms (axes (Var k)) e)

def code (e k : ℕ) (i : Arguments e k) := i.1
def list (F : Finset (H → ℝ)) (j : Fin F.card) := (F.equivFin.symm j).val

lemma code_cost (i : Arguments e k) : Span (axes (Var k)) e (code e k i) :=
  mem_forms.mp i.property

lemma code_card (e k : ℕ) : Fintype.card (Arguments e k) ≤ (1+2*(k+1))^e := by
  unfold Arguments
  rw [Fintype.card_coe]
  have hh : (axes (Var k)).card ≤ k+1 := card_image_le.trans (by simp [Var])
  exact (forms_card _ _).trans (Nat.pow_le_pow_left (by omega) _)

omit [AddCommGroup H] in
lemma list_mem (F : Finset (H → ℝ)) (j : Fin F.card) : list F j ∈ F :=
  (F.equivFin.symm j).property

lemma realize {c : Params k H} {y : H} (hy : Span (points c) e y) :
    ∃ i : Arguments e k, lin (code e k i) (tuple c) = y := by
  have ht (z) (hz : z ∈ points c) : ∃ u ∈ axes (Var k), readLin (tuple c) u = z := by
    rw [points_tuple] at hz
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact ⟨dir j,mem_image_of_mem _ (mem_univ _),lin_dir j (tuple c)⟩
  obtain ⟨p,hp,he⟩ := hy.lift ht
  exact ⟨⟨p,mem_forms.mpr hp⟩,he⟩

lemma encode_single {F : Finset (H → ℝ)} {c : Params k H} {g : H → ℝ}
    (h : Good e L F g c) : ∃ u : Arguments e k → Row F.card,
      (∀ j l, |u j l| ≤ (2:ℤ)^L) ∧
      alt (fun t => g (slot t c)) = expression (code e k) u (list F) (tuple c) := by
  let f := fun z : Arguments e k × Fin F.card =>
    list F z.2 (lin (code e k z.1) (tuple c))
  have h₁ (z) (hz : z ∈ generators e F (points c)) : ∃ i, f i = z := by
    obtain ⟨u,hu,y,hy,rfl⟩ := mem_generators.mp hz
    obtain ⟨j,rfl⟩ := realize hy
    exact ⟨(j,F.equivFin ⟨u,hu⟩),by simp [f,list]⟩
  obtain ⟨v,hv,hg⟩ := Span.destr h f h₁
  refine ⟨fun j l => v (j,l),fun j l => by simpa using hv (j,l),?_⟩
  simpa only [expression,pairFn,pair,Fintype.sum_prod_type,zsmul_eq_mul,f] using hg

lemma encode {F : Finset (H → ℝ)} (e k : ℕ) (g : H → ℝ) (L : ℕ) :
    ∃ a : Params k H → Arguments e k → Row F.card,
      (∀ c, Bounded (code e k) (a c) e L) ∧
      ∀ c, Good e L F g c → alt (fun t => g (slot t c)) =
        expression (code e k) (a c) (list F) (tuple c) := by
  have hh (c : Params k H) : ∃ u : Arguments e k → Row F.card,
      (∀ j l, |u j l| ≤ (2:ℤ)^L) ∧ (Good e L F g c →
      alt (fun t => g (slot t c)) = expression (code e k) u (list F) (tuple c)) := by
    by_cases hc : Good e L F g c
    · obtain ⟨u,hb,hu⟩ := encode_single hc
      exact ⟨u,hb,fun _ => hu⟩
    · exact ⟨0,by simp,fun h => (hc h).elim⟩
  choose a hb he using hh
  exact ⟨a,fun c => ⟨code_cost,hb c⟩,he⟩

def boxSet (L : ℕ) := Icc (-(2:ℤ)^L) ((2:ℤ)^L)
abbrev Pattern (I : Type) (d L : ℕ) := I → Fin d → ↥(boxSet L)
def label {p : I → Var k → ℤ} {a : Params k H → I → Row d}
    (ha : ∀ c, Bounded p (a c) e L) (c : Params k H) : Pattern I d L :=
  fun i j => ⟨a c i j,mem_Icc.mpr (abs_le.mp ((ha c).2 i j))⟩

def massBits (L : ℕ) := L + 3 * ((L+2)*L*L)

lemma pattern_size (hd : d ≤ L) (hi : Fintype.card I ≤ L) :
    Counting.size (Pattern I d L × Pattern I d L × Pattern I d L) ≤
      (2:ℝ)^(3 * ((L+2)*L*L)) := by
  have hb : Fintype.card ↥(boxSet L) ≤ 2^(L+2) := by
    rw [Fintype.card_coe,boxSet,Int.card_Icc,pow_add,pow_two]
    have ht : 0 < (2:ℤ)^L := by positivity
    rw [Int.toNat_le]
    push_cast
    linarith
  have hp : Fintype.card (Pattern I d L) ≤ 2^((L+2)*L*L) := by
    unfold Pattern
    rw [Fintype.card_fun,Fintype.card_fun,Fintype.card_fin,pow_mul,pow_mul]
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left hb d) _).trans
      ((Nat.pow_le_pow_left (Nat.pow_le_pow_right (by positivity) hd) _).trans
        (Nat.pow_le_pow_right (by positivity) hi))
  rw [Counting.size,Fintype.card_prod,Fintype.card_prod,mul_comm 3,pow_mul,pow_succ,pow_two]
  exact_mod_cast (Nat.mul_le_mul hp (Nat.mul_le_mul hp hp)).trans_eq (mul_assoc _ _ _).symm

omit [AddCommGroup H] [Fintype I] in
lemma same_label {p : I → Var k → ℤ} {a : Params k H → I → Row d}
    {ha : ∀ c, Bounded p (a c) e L} {c c' : Params k H}
    (hh : label ha c = label ha c') : a c = a c' :=
  funext fun i => funext fun j => congrArg Subtype.val (congrFun (congrFun hh i) j)

end Reduce
#print axioms Reduce.encode
#print axioms Reduce.pattern_size
end Cyclic.Orders.Agreement
end
