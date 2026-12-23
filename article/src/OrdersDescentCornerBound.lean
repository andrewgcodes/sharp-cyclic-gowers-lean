import OrdersDescentCornerApprox
import GowersCS

/-! Each separated product is controlled by the order-(step + 1) uniformity
norm at its base vertex. The constant is fixed by the product and
is uniform in the group, orbit, and function at the base vertex. -/

noncomputable section
namespace Cyclic.Orders.Nil.Corner
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false
variable {d : ℕ} {G : Model d} {H : Type} [AddCommGroup H] [Fintype H]

omit [Fintype H] in
def orbitCube {g : H → Vec d} (hg : G.Polynomial g) (h : Fin (G.step+1) → H) (x : H) :
    G.cubes (G.step+1) :=
  ⟨fun v => G.project (g (Gowers.vertex h x v)),by
    obtain ⟨f,hf,heq⟩ := hg (G.step+1) x h
    exact ⟨f,hf,fun v => G.project_eq.mpr (heq v)⟩⟩

omit [Fintype H] in
theorem orbit_base {g : H → Vec d} (hg : G.Polynomial g) (h : Fin (G.step+1) → H) (x : H) :
    (orbitCube hg h x).val ∅ = G.project (g x) := by
  change G.project (g (Gowers.vertex h x ∅)) = _
  rw [Gowers.vertex_empty]

def pairing (f : G.cubes (G.step+1) → ℂ) {g : H → Vec d} (hg : G.Polynomial g) (r : H → ℂ) :=
  𝔼 h : Fin (G.step+1) → H, 𝔼 x, r x * f (orbitCube hg h x)

def entries (F : Vertex (G.step+1) → C(G.Space,ℂ)) (g : H → Vec d) (r : H → ℂ) (v : Vertex (G.step+1)) (x : H) : ℂ :=
  if v = ∅ then r x else Gowers.twist v.card (F v (G.project (g x)))

lemma twice (j : ℕ) (z : ℂ) : Gowers.twist j (Gowers.twist j z) = z := by
  unfold Gowers.twist
  split <;> simp

lemma paired_word (F : Vertex (G.step+1) → C(G.Space,ℂ)) {g : H → Vec d}
    (hg : G.Polynomial g) (r : H → ℂ) :
    pairing (word G F) hg r = Gowers.mixed (entries F g r) := by
  apply expect_congr rfl
  intro h _
  apply expect_congr rfl
  intro x _
  rw [Gowers.cube, ← mul_prod_erase _ _ (mem_univ (∅ : Vertex (G.step+1)))]
  rw [Gowers.vertex_empty,entries,if_pos rfl,card_empty,
    show Gowers.twist 0 (r x) = r x from rfl]
  congr 1
  apply prod_congr rfl
  intro v hv
  rw [entries,if_neg (mem_erase.mp hv).1,twice]
  rfl

lemma uniform_bound (k : ℕ) {f : H → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ x, ‖f x‖ ≤ A) : Gowers.U k f ≤ A := by
  apply (pow_le_pow_iff_left₀ (Gowers.U_nonneg _ _) hA (show (2:ℕ)^k ≠ 0 by positivity)).mp
  rw [Gowers.U_pow_norm,Gowers.mixed]
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply expect_le univ_nonempty
  intro h _
  apply (RCLike.norm_expect_le (K := ℂ)).trans
  apply expect_le univ_nonempty
  intro x _
  rw [Gowers.cube,norm_prod]
  have hu (v : Vertex k) (_ : v ∈ univ) :
      ‖Gowers.twist v.card (f (Gowers.vertex h x v))‖ ≤ A := by
    rw [Gowers.norm_twist]; exact hf _
  simpa only [prod_const, card_univ, Fintype.card_finset,Fintype.card_fin] using
    prod_le_prod (fun _ _ => norm_nonneg _) hu

lemma word_bound (F : Vertex (G.step+1) → C(G.Space,ℂ)) {g : H → Vec d}
    (hg : G.Polynomial g) (r : H → ℂ) :
    ‖pairing (word G F) hg r‖ ≤ (∏ v ∈ rest G, ‖F v‖) * Gowers.U (G.step+1) r := by
  rw [paired_word]
  refine (Gowers.gowers_CS _).trans ?_
  rw [← prod_erase_mul _ _ (mem_univ (∅ : Vertex (G.step+1)))]
  have hb : entries F g r ∅ = r := funext fun _ => if_pos rfl
  rw [hb]
  apply mul_le_mul_of_nonneg_right _ (Gowers.U_nonneg _ _)
  apply prod_le_prod (fun _ _ => Gowers.U_nonneg _ _)
  intro v hv
  apply uniform_bound _ (norm_nonneg _)
  intro x
  rw [entries,if_neg (mem_erase.mp hv).1,Gowers.norm_twist]
  exact (F v).norm_coe_le_norm _

theorem Products.bound {f : G.cubes (G.step+1) → ℂ} (hf : Products G f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {H : Type} [AddCommGroup H] [Fintype H] {g : H → Vec d}
      (hg : G.Polynomial g) (r : H → ℂ), ‖pairing f hg r‖ ≤ L * Gowers.U (G.step+1) r := by
  induction hf with
  | term c F =>
    refine ⟨‖c‖ * ∏ v ∈ rest G, ‖F v‖,mul_nonneg (norm_nonneg _) (prod_nonneg fun _ _ => norm_nonneg _),?_⟩
    intro H _ _ g hg r
    have he : pairing (fun q => c * word G F q) hg r = c * pairing (word G F) hg r := by
      simp only [pairing,mul_left_comm (r _) c,← mul_expect]
    rw [he,norm_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (word_bound F hg r) (norm_nonneg _)
  | @add f j _ _ ih ij =>
    obtain ⟨L,hL,hl⟩ := ih
    obtain ⟨M,hM,hm⟩ := ij
    refine ⟨L+M,add_nonneg hL hM,?_⟩
    intro H _ _ g hg r
    have he : pairing (fun q => f q + j q) hg r = pairing f hg r + pairing j hg r := by
      simp only [pairing,mul_add,expect_add_distrib]
    rw [he,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hl hg r) (hm hg r))

#print axioms paired_word
#print axioms word_bound
#print axioms Products.bound
end Cyclic.Orders.Nil.Corner
end
