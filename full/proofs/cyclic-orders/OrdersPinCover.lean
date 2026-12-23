import OrdersPinCenter

/-! The two endpoint labels and one middle label specify
the five successive edges. No metric or triangle inequality on
the candidate labels is used. -/
noncomputable section
namespace Cyclic.Orders.Joint.Pin
open Finset
open scoped Classical BigOperators ComplexConjugate Pointwise
set_option autoImplicit false

namespace Degrees
variable {A B C I V : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype I]

def meet (R : V → V → Prop) (v w : V) := ∃ h, R v h ∧ R w h
def four (R : V → V → Prop) (v w : V) := ∃ h, meet R h v ∧ meet R h w
def five (R : V → V → Prop) (v w : V) := ∃ h, four R v h ∧ R h w

theorem cover [Nonempty B] [Nonempty I] (μ : Law A) (ν : Law B) (ρ : Law C)
    {D δ ε : ℝ}
    (x : A → B → ℝ) (y : A → C → ℝ) (z : B → C → ℝ)
    (hx : ∀ a b, 0 ≤ x a b ∧ x a b ≤ D) (hy : ∀ a c, 0 ≤ y a c ∧ y a c ≤ D)
    (hz : ∀ b c, 0 ≤ z b c)
    (h₁ : ∀ a b, 0 < x a b → ρ.avg (fun c => y a c * z b c) ≤ 2)
    (h₂ : ∀ a c, 0 < y a c → ν.avg (fun b => x a b * z b c) ≤ 2)
    (bad : B → C → Prop) (h₃ : ∀ b c, ¬bad b c → μ.avg (fun a => x a b * y a c) ≤ 2)
    (he : triangle ν ρ (fun b c => gate (bad b c)) ≤ ε)
    (f : A → B → C → ℝ) (hf : ∀ a b c, 0 ≤ f a b c)
    (hF : ∀ a b c, f a b c ≤ x a b * y a c * z b c)
    (hδ : 0 ≤ δ) (hd : δ ≤ total μ ν ρ f)
    (htiny : 32*(Fintype.card I:ℝ)^2*D^2*ε ≤ δ^2)
    (R : V → V → Prop) (t : A → B → C → V)
    (U : A → I → V) (W : B → I → V) (Z : C → I → V)
    (i j k : A → B → C → I)
    (hR : ∀ a b c, 0 < f a b c →
      R (U a (i a b c)) (t a b c) ∧ R (W b (j a b c)) (t a b c) ∧
      R (Z c (k a b c)) (t a b c)) :
    ∃ b l, δ^3/(128*(Fintype.card I:ℝ)^4) ≤ total μ ν ρ
      (fun a' b' c' => if five R (W b l) (t a' b' c') then f a' b' c' else 0) := by
  let P := (Fintype.card I:ℝ)
  have hp : 0 < P := Nat.cast_pos.mpr Fintype.card_pos
  let τ := δ/(2*P)
  have ht : 0 ≤ τ := by unfold τ; positivity
  let q := amount μ ν f k
  let L := keep μ ν f k τ
  let g := fun l a b c => if i a b c = l then L a b c else 0
  have hg (l a b c) : 0 ≤ g l a b c := by
    unfold g L keep
    split_ifs <;> first | exact hf a b c | exact le_rfl
  have hlo : δ/2 ≤ ∑ l, total μ ν ρ (g l) := by
    rw [total_sum]
    have ht' : P*τ = δ/2 := by unfold τ;field_simp
    have h := pruning μ ν ρ f k ht
    rw [ht'] at h
    have h' : δ/2 ≤ total μ ν ρ L := by unfold L;linarith
    simpa only [g,Finset.sum_ite_eq,mem_univ,if_true] using h'
  let u := fun l a b => ∃ m, meet R (U a l) (W b m)
  let v := fun l a c => ∃ m, τ ≤ q c m ∧ meet R (U a l) (Z c m)
  let J := fun b l c => ∃ m, τ ≤ q c m ∧ four R (W b l) (Z c m)
  let F := fun b c => ∃ l, J b l c
  have hh (l a b c) (h : 0 < g l a b c) :
      u l a b ∧ v l a c ∧ g l a b c ≤ x a b * y a c * z b c := by
    unfold g L keep at h ⊢
    split_ifs at h ⊢ <;> try exact (lt_irrefl _ h).elim
    rename_i heq hq
    obtain ⟨h₁,h₂,h₃⟩ := hR a b c h
    rw [heq] at h₁
    exact ⟨⟨j a b c,t a b c,h₁,h₂⟩,⟨k a b c,hq,t a b c,h₁,h₃⟩,hF _ _ _⟩
  have link (l a b c) (h₁ : u l a b) (h₂ : v l a c) : F b c := by
    obtain ⟨r,hr⟩ := h₁
    obtain ⟨s,hs,hs'⟩ := h₂
    exact ⟨r,s,hs,U a l,hr,hs'⟩
  have hmass := lists μ ν ρ x y z hx hy hz h₁ h₂ bad h₃ u v F link g hg hh
  have hm := force_mass hp hδ hlo hmass
    ((mul_le_mul_of_nonneg_left he (by positivity)).trans htiny)
  obtain ⟨b,l,hl⟩ := pick ν ρ J
  refine ⟨b,l,?_⟩
  have hb : δ^2/(64*P^2) ≤ P*(ρ.avg fun c => gate (J b l c)) := hm.trans hl
  have hk := (div_le_iff₀ (by positivity : 0 < 64*P^2)).mp hb
  have hk' : δ^3/(128*P^4) ≤ τ*(ρ.avg fun c => gate (J b l c)) := by
    unfold τ
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hk hδ]
  refine hk'.trans (lift_mass μ ν ρ f hf k _ _ ?_)
  intro c h
  obtain ⟨m,hm,hm'⟩ := h
  refine ⟨m,hm,fun a b' hpos heq => ⟨Z c m,hm',?_⟩⟩
  simpa only [heq] using (hR a b' c hpos).2.2

#print axioms cover
end Degrees
end Cyclic.Orders.Joint.Pin
end
