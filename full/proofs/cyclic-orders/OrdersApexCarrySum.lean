import OrdersApexCarryIdentity
import OrdersDescentNP

/-! A primitive and a fixed list on the base group can be scaled
together by an arbitrary real coefficient. To aggregate several
primitives we concatenate the lists, retaining integer coefficients
and the same good cubes. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Carry
open Finset
open scoped Classical BigOperators
set_option autoImplicit false
variable {H J I T S : Type} [AddCommGroup H] [AddCommGroup J] {k e B L : ℕ}

def Rows [Fintype I] (B : ℕ) (F : I → H → ℝ) (c : Params k H) (θ : ℝ) : Prop :=
  ∃ z : Word k → I → ℤ, (∀ t i, |z t i| ≤ (2:ℤ)^B) ∧
    θ = ∑ t, ∑ i, (z t i:ℝ) * F i (slot t c)

def Reduction (ρ : J →+ H) (k e B : ℕ) (good : Params k H → T → Prop)
    (A : Params k H → T → ℝ) : Prop :=
  ∃ Z : J → ℝ, NP (k-1) B Z ∧ ∃ r ≤ B, ∃ F : Fin r → H → ℝ,
    (∀ i, NP (e-1) B (F i)) ∧
    ∀ (x : Params k J) (c : Params k H), (∀ t, ρ (slot t x) = slot t c) →
      ∀ a, good c a → Rows B F c (A c a - alt (fun t => Z (slot t x)))

variable {ρ : J →+ H} {good : Params k H → T → Prop} {A : Params k H → T → ℝ}

theorem build [Fintype I] {Z : J → ℝ} (hZ : NP (k-1) B Z)
    (hI : Fintype.card I ≤ B) (F : I → H → ℝ) (hF : ∀ i, NP (e-1) B (F i))
    (h : ∀ (x : Params k J) (c : Params k H), (∀ t, ρ (slot t x) = slot t c) →
      ∀ a, good c a → Rows B F c (A c a - alt (fun t => Z (slot t x)))) :
    Reduction ρ k e B good A := by
  let E := (Fintype.equivFin I).symm
  refine ⟨Z,hZ,_,hI,fun i => F (E i),fun i => hF _,?_⟩
  intro x c hc a ha
  obtain ⟨z,hz,he⟩ := h x c hc a ha
  refine ⟨fun t i => z t (E i),fun t i => hz _ _,he.trans ?_⟩
  exact sum_congr rfl (fun t _ => (Fintype.sum_equiv E _ _ (fun _ => rfl)).symm)

theorem Reduction.mono (h : Reduction ρ k e B good A) (hL : B ≤ L) :
    Reduction ρ k e L good A := by
  obtain ⟨Z,hZ,r,hr,F,hF,hh⟩ := h
  refine ⟨Z,hZ.mono hL,r,hr.trans hL,F,fun i => (hF i).mono hL,?_⟩
  intro x c hc a ha
  obtain ⟨z,hz,he⟩ := hh x c hc a ha
  exact ⟨z,fun t i => (hz t i).trans (pow_le_pow_right₀ (by norm_num) hL),he⟩

theorem Reduction.pull (h : Reduction ρ k e B good A) {next : Params k H → S → Prop}
    (f : S → T) (hf : ∀ c a, next c a → good c (f a)) :
    Reduction ρ k e B next (fun c a => A c (f a)) := by
  obtain ⟨Z,hZ,r,hr,F,hF,hh⟩ := h
  exact ⟨Z,hZ,r,hr,F,hF,fun x c hc a ha => hh x c hc _ (hf c a ha)⟩

theorem Reduction.scale (h : Reduction ρ k e B good A) (α : ℝ) :
    Reduction ρ k e B good (fun c a => α * A c a) := by
  obtain ⟨Z,hZ,r,hr,F,hF,hh⟩ := h
  refine ⟨_,hZ.scale α,r,hr,fun i y => α * F i y,fun i => (hF i).scale _,?_⟩
  intro x c hc a ha
  obtain ⟨z,hz,he⟩ := hh x c hc a ha
  refine ⟨z,hz,?_⟩
  have hs := congrArg (α * ·) he
  simp only [alt_real,mul_sub,mul_sum,mul_left_comm α] at hs
  rw [alt_real]
  exact hs

lemma alt_sum [Fintype I] (Z : I → Word k → ℝ) :
    alt (fun t => ∑ i, Z i t) = ∑ i, alt (Z i) := by
  simp only [alt,Finset.smul_sum]
  exact sum_comm

theorem combine [Fintype I] (hI : Fintype.card I ≤ B)
    {f : I → Params k H → T → ℝ} (h : ∀ i, Reduction ρ k e B good (f i)) :
    Reduction ρ k e (B^2) good (fun c a => ∑ i, f i c a) := by
  choose Z hZ r hr F hF hrow using h
  have hb : B ≤ B^2 := Nat.le_self_pow (by decide) _
  have hsize : Fintype.card (Σ i, Fin (r i)) ≤ B^2 := by
    simp only [Fintype.card_sigma,Fintype.card_fin]
    refine (sum_le_sum (fun i _ => hr i)).trans ?_
    rw [sum_const,card_univ,smul_eq_mul,sq]
    exact Nat.mul_le_mul_right _ hI
  refine build (NP.sum_le hI hZ) hsize (fun a => F a.1 a.2)
    (fun a => (hF _ _).mono hb) ?_
  intro x c hc a ha
  choose z hz he using fun i => hrow i x c hc a ha
  refine ⟨fun t j => z j.1 t j.2,fun t j =>
    (hz _ _ _).trans (pow_le_pow_right₀ (by norm_num) hb),?_⟩
  rw [alt_sum (fun i t => Z i (slot t x)),← sum_sub_distrib]
  simp only [he,Fintype.sum_sigma]
  exact sum_comm

def Good (k e L : ℕ) (v : H → ℝ) (c : Params k H) (w : Word k → ℤ) :=
  (∀ t, |w t| ≤ (2:ℤ)^L) ∧ Star e w v c

def weighted (f : H → ℝ) (c : Params k H) (w : Word k → ℤ) :=
  ∑ t, (w t:ℝ) * f (slot t c)

abbrev Single (ρ : J →+ H) (k e L B : ℕ) (f v : H → ℝ) :=
  Reduction ρ k e B (Good k e L v) (weighted f)

theorem weighted_sum [Fintype I] (f : I → H → ℝ) (α : I → ℝ) :
    weighted (k := k) (fun y => ∑ i, α i * f i y) =
      fun c w => ∑ i, α i * weighted (f i) c w := by
  funext c w
  simp only [weighted,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

#print axioms build
#print axioms Reduction.scale
#print axioms combine
end Cyclic.Orders.Agreement.Carry
end
