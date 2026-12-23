import OrdersPartnersNearFourNoiseDefs
import OrdersPartnersNearFourFiniteDefs
import OrdersPeel

/-! The sample size is chosen only after the KL budget and the
difference-set exponent. The arc width used for the Fourier test
is fixed independently of that sample size. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Observation
open Finset
open Sharp (eps)
open scoped Classical BigOperators Pointwise
set_option autoImplicit false

variable {G I J X Y : Type} [AddCommGroup G] {n : ℕ}

def alphabet (S : Finset G) (u : I → G → X) (v : J → G → Y) (i : I × J) :=
  partDiff S (u i.1) ∪ partDiff S (v i.2)

lemma alphabet_zero (S : Finset G) (hs : S.Nonempty) (u : I → G → X)
    (v : J → G → Y) (i : I × J) : 0 ∈ alphabet S u v i := by
  obtain ⟨x,hx⟩ := hs
  exact mem_union_left _ (mem_partDiff.mpr ⟨x,hx,x,hx,rfl,sub_self _⟩)

lemma part_neg {S : Finset G} {u : G → X} {x : G} (hx : x ∈ partDiff S u) :
    -x ∈ partDiff S u := by
  obtain ⟨a,ha,b,hb,he,rfl⟩ := mem_partDiff.mp hx
  exact mem_partDiff.mpr ⟨b,hb,a,ha,he.symm,(neg_sub _ _).symm⟩

lemma alphabet_neg (S : Finset G) (u : I → G → X) (v : J → G → Y) (i : I × J)
    (x : G) (hx : x ∈ alphabet S u v i) : -x ∈ alphabet S u v i := by
  rcases mem_union.mp hx with h|h
  · exact mem_union_left _ (part_neg h)
  exact mem_union_right _ (part_neg h)

def narrow (d : ℕ) (D : I → Finset (Fourier.Char G)) (i : I) (w : G) :=
  ∀ x ∈ D i, ‖x w - 1‖ ≤ eps d

def accepted (t : ℕ) (B : I → G → Prop) (i : I) (y : Fourier.Char G) :=
  ∀ w, B i w → ‖y w - 1‖ ≤ eps t

def Sampled : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ C d : ℕ, 2 ≤ C ∧ 1 ≤ d ∧ ∀ A : ℕ, 1 ≤ A → ∃ n₀ : ℕ,
    ∀ n : ℕ, 2 ≤ n → n₀ ≤ n → ∃ m : ℕ, A*n ≤ m ∧
    ∀ {G I J X Y : Type} [Fintype G] [AddCommGroup G] [Fintype I] [Fintype J],
      Real.log (Fintype.card G) ≤ (n:ℝ)^3 →
      Real.log (Fintype.card G) ≤ (2:ℝ)^n →
      ∀ S : Finset (Fourier.Char G), S.Nonempty → (S+S).card ≤ 2^n*S.card →
      ∀ (p : Law I) (q : Law J) (E : I × J → Prop), eps n ≤ (p.prod q).probability E →
      ∀ (u : I → Fourier.Char G → X) (v : J → Fourier.Char G → Y),
        (∀ i, (S.image (u i)).card ≤ 2^n) → (∀ j, (S.image (v j)).card ≤ 2^n) →
        ∃ (Ω : Type) (_ : Fintype Ω) (μ F : Law Ω) (R : Ω → I × J → Prop),
          Batch ((p.prod q).given E) μ R m ∧ F.dominated id μ ∧
          F.KL μ ≤ ((C*m*n:ℕ):ℝ) ∧
          1/2 ≤ F.probability (fun f => S.card ≤ 2^(C*n)*
            ((S-S).filter (fun y => ∀ i, R f i →
              accepted (a*n) (narrow (d*n) (alphabet S u v)) i y)).card)

lemma cubic_le {n : ℕ} (hn : 10 ≤ n) : (n:ℝ)^3 ≤ (2:ℝ)^n := by
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : (10:ℝ) ≤ n := by exact_mod_cast hn
    have ht : (n:ℝ)+1 ≤ (11/10)*n := by linarith
    rw [Nat.cast_add,Nat.cast_one,pow_succ (2:ℝ) n]
    apply (pow_le_pow_left₀ (by positivity) ht 3).trans
    rw [mul_pow,mul_comm ((2:ℝ)^n)]
    exact mul_le_mul (by norm_num) ih (by positivity) (by norm_num)

#print axioms cubic_le
end Cyclic.Orders.NearFour.Observation
end
