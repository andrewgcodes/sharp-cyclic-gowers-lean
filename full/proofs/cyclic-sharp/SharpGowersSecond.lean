import SharpGowersMixed
import SharpGowersRank

/-! Rank O(n²) for a popular family of second derivative frequencies. -/

noncomputable section
namespace Cyclic.Sharp.Select
open Finset Counting
open scoped BigOperators Pointwise ComplexConjugate
set_option autoImplicit false
open scoped Classical
open Gowers (U delta)
variable {H : Type} [AddCommGroup H] [Fintype H]
variable {d n p : ℕ} [NeZero p]


theorem double_graph {f : Grid p d → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (hn : 2 ≤ n)
    {S : Finset (Z d)} (hs : honest p (diff (diff (diff S))))
    (P : Pair p d → Prop) (q : Pair p d → S)
    (he : eps (n*16+1) ≤ ‖𝔼 z, score (row f) P (fun x => (q x).val) z‖) :
    eps (2176*n) ≤ Cube.pr (Cube.valid P (fun x => (q x).val)) := by
  rw [← cube_exact _ _ (fun x _ => (q x).property) hs]
  apply le_trans (eps_mono (show (n*16+1)*(16*8) ≤ 2176*n by omega))
  apply le_trans (mean_power _ (by decide : 0 < 16*8) he)
  refine expect_le_expect fun z _ => ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) (double_score hf _ _ z) _

theorem second_capture {f : Grid p d → ℂ} (A : Endo p d) {S : Finset (Z d)}
    (q : Pair p d → S) (L : Finset (Pair p d)) (ha : kills A (L.image (fun x => (q x).val)))
    {r t : ℕ}
    (hl : eps t ≤ Cube.pr (· ∈ L))
    (hp : ∀ x ∈ L, eps r ≤ ‖hat (row f x) (q x).val‖^2) :
    eps (t+r) ≤ 𝔼 z, U 2 (delta (A z) f)^4 := by
  let F := fun u : Pair p d => 𝔼 x, ‖avg A (row f u) x‖^2
  have he : (𝔼 z, U 2 (delta (A z) f)^4) = 𝔼 u, F u := by
    rw [avg_U2,pair_expect]
    rfl
  rw [he,← eps_mul]
  refine popular_bound (fun _ => expect_nonneg fun _ _ => sq_nonneg _) hl ?_ (eps_pos _).le
  intro x hx
  exact (hp x hx).trans (hat_le_avg ha (mem_image_of_mem _ hx) _)

theorem second : Second := by
  obtain ⟨C,hC,h⟩ := retained_rank
  refine ⟨C*2176^2+17,by omega,?_⟩
  intro n p d _ hn S c hc hf hu
  let f := synth p S c
  have hh (u : Pair p d) : ∀ x, ‖row f u x‖ ≤ 1 := delta_unit (delta_unit hf _) _
  have hr : eps (n*16) ≤ 𝔼 u : Pair p d, U 2 (row f u)^4 := by
    rw [row_mean, ← eps_pow]
    exact pow_le_pow_left₀ (eps_pos _).le hu _
  obtain ⟨P,q,hp,he⟩ := peaks (row f) hh hc.2.2.1
    (fun u => delta_delta_synth S c (u 0) (u 1)) hr
  have hq := double_graph hf hn hc.2.2.2.2 P q he
  obtain ⟨L,hL,ha,hrank⟩ := h (by omega : 2 ≤ 2176*n) P _ hq
  refine ⟨L.image (fun x => (q x).val),?_,hrank.trans ?_,?_⟩
  · intro k hk
    obtain ⟨x,_,rfl⟩ := mem_image.mp hk
    exact (q x).property
  · rw [mul_pow, Nat.add_mul, Nat.mul_assoc]
    omega
  · intro A hA
    apply le_trans _ (second_capture A q L hA hL (fun x hx => hp x (ha x hx)))
    apply eps_mono
    have hl : C*2176 ≤ C*2176^2 := Nat.mul_le_mul_left _ (by decide)
    have hb := Nat.mul_le_mul_right n hl
    rw [Nat.add_mul,← Nat.mul_assoc C 2176 n]
    omega

#print axioms second
end Cyclic.Sharp.Select
