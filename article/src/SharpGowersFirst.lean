import SharpGowersMixed

/-! First derivative frequencies over a possibly singular family of shifts.
No passage to an inverse of A, or a division by the grid order, is used. -/

noncomputable section
namespace Cyclic.Sharp.Select
open Finset Counting
open scoped BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
open scoped Classical
open Gowers (U delta)
variable {H : Type} [AddCommGroup H] [Fintype H]
variable {d n p : ℕ} [NeZero p]


theorem single_graph {f : Grid p d → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (hn : 2 ≤ n)
    (A : Endo p d) {S : Finset (Z d)} (hs : honest p (diff (diff S)))
    (P : Grid p d → Prop) (q : Grid p d → S)
    (he : eps (n+1) ≤ ‖𝔼 z, score (fun x => delta (A x) f) P (fun x => (q x).val) z‖) :
    eps (8*n) ≤ Cube.pr (sqGood P (fun x => (q x).val)) := by
  rw [← square_exact _ _ (fun x _ => (q x).property) hs]
  apply le_trans (eps_mono (show (n+1)*4 ≤ 8*n by omega))
  apply le_trans (mean_power _ (by decide : 0 < 4) he)
  exact expect_le_expect fun z _ =>
    pow_le_pow_left₀ (norm_nonneg _) (single_score hf A _ _ z) _

theorem project_energy {f : Grid p d → ℂ} (A B : Endo p d) {Y : Finset (Z d)}
    (hB : kills (A.comp B) Y) {S : Finset (Z d)}
    {P : Grid p d → Prop} {q : Grid p d → S} {t : ℕ}
    (hp : ∀ x, P x → eps (n+1) ≤ ‖hat (delta (A x) f) (q x).val‖^2)
    (hy : eps t ≤ Cube.pr (fun x => P x ∧ (q x).val ∈ Y)) :
    eps (t+(n+1)*2) ≤ energy A B f := by
  rw [← eps_mul,← eps_pow]
  unfold energy
  apply popular_bound (fun _ => by positivity) hy _ (sq_nonneg _)
  intro x hx
  have h := projected_U2 hB hx.2 (delta (A x) f)
  have he := (hp x hx.1).trans (pow_le_pow_left₀ (norm_nonneg _) h 2)
  rw [show (4:ℕ) = 2*2 by rfl,pow_mul]
  exact pow_le_pow_left₀ (eps_pos _).le he _

theorem first (hw : Weighted) : First := by
  obtain ⟨C,hC⟩ := weighted_graph hw
  refine ⟨C*8+4,by omega,?_⟩
  intro n p d _ hn S c hc hf A hu
  let f := synth p S c
  let F := fun x => delta (A x) f
  have hF (x) : ∀ y, ‖F x y‖ ≤ 1 := delta_unit hf _
  obtain ⟨P,q,hp,he⟩ := peaks F hF hc.2.1 (fun a => delta_synth S c (A a)) hu
  have hq := single_graph hf hn A hc.2.2.1 P q he
  obtain ⟨Y,hY,hr,hy⟩ := hC (by omega : 2 ≤ 8*n) _ P q hq
  refine ⟨Y,hY,hr.trans ?_,?_⟩
  · rw [Nat.add_mul,Nat.mul_assoc]
    omega
  · intro B hB
    apply le_trans _ (project_energy A B hB hp hy)
    apply eps_mono
    rw [Nat.add_mul (C*8),Nat.mul_assoc]
    omega

#print axioms first
end Cyclic.Sharp.Select
