import OrdersNetworkNearFourContract
import OrdersNetworkNearFourShift
import GowersOrthogonality

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
namespace Mask
variable {P Q Z X : Law G} {s u : G → Prop} {m n : ℕ} {ε : ℝ}

variable {B T : ℕ} {Z₀ : Law G} {L : ℝ} {C : I → ℕ → G → Prop} {Y : I → Law G}
variable [Nonempty I]

omit [Nonempty I] in
lemma average_cons (f : (Fin (m+1) → I) → ℝ) :
    (𝔼 r, f r) = 𝔼 r : Fin m → I, 𝔼 i : I, f (Fin.cons i r) := by
  let E : I × (Fin m → I) ≃ (Fin (m+1) → I) := Fin.consEquiv (fun _ => I)
  rw [← Fintype.expect_equiv E (fun x => f (E x)) f (fun _ => rfl),
    ← univ_product_univ,expect_product,expect_comm]
  rfl

lemma Input.iterate (h : Input C Y Z₀ B T ε) (hZ : ∃ U, Z = Z₀.conv U)
    (hs : Settled Y B L ε Z) (hL : 2 ≤ L) (hb : 1 ≤ B)
    (hn : B^(2*m)*n ≤ T) :
    (𝔼 r : Fin (m+1) → I, cap Z (common C r n)) ≤ phi Y Z₀ / L^m + 6*ε := by
  have hpos : 0 < L := by linarith
  induction m generalizing n with
  | zero =>
    simp only [mul_zero,pow_zero,one_mul,div_one] at hn ⊢
    rw [average_cons]
    apply expect_le univ_nonempty
    intro r _
    apply (expect_le_expect (fun i _ => h.first hZ hn (Fin.cons i r))).trans
    simp only [Fin.cons_zero,expect_add_distrib,Fintype.expect_const,phi]
    linarith only [h.pos]
  | succ m ih =>
    have hn' : n ≤ T := (Nat.le_mul_of_pos_left n (by positivity)).trans hn
    rw [average_cons]
    apply (expect_le_expect (fun r _ => h.step hZ hs hn' r)).trans
    rw [expect_add_distrib,Fintype.expect_const,← expect_div]
    have ha : B^(2*m)*(B*(B*n)) ≤ T := by
      rw [Nat.mul_succ,pow_add,sq,mul_assoc,mul_assoc] at hn
      exact hn
    refine (add_le_add (div_le_div_of_nonneg_right (ih ha) hpos.le) le_rfl).trans ?_
    have ht : 6*ε/L ≤ 3*ε := (div_le_iff₀ hpos).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hL h.pos.le])
    rw [add_div,div_div,pow_succ]
    linarith

omit [Fintype G] [Fintype I] [Nonempty I] in
lemma Additive.mult {A : ℕ → G → Prop} (h : Additive A)
    {x : G} (hx : A n x) (m : ℕ) : A (m*n) (m • x) := by
  induction m with
  | zero => rw [zero_smul]; exact h.1 _
  | succ m ih => rw [succ_nsmul,Nat.succ_mul]; exact h.2.2 ih hx

def safe (Z : Law G) (B : ℕ) : Finset G :=
  univ.filter fun v => ∀ j : ℕ, j ≤ B → (∑ x, |Z.mass (x+j•v)-Z.mass x|) ≤ 1/3

omit [Fintype I] [Nonempty I] in
lemma safe_of_cap (ha : ∀ i, Additive (C i)) {r : Fin m → I}
    (hc : cap Z (common C r (B*n)) ≤ 1/1000) :
    ∀ v, common C r n v → v ∈ safe Z B := by
  intro v hv
  refine mem_filter.mpr ⟨mem_univ _,fun j hj => translation Z _ ((le_cap _ ?_).trans hc)⟩
  intro x hx
  obtain ⟨b,_,rfl⟩ := (Law.map_support _ _ x).mp hx
  have h := common_add ha r
  cases b
  · exact h.1 _
  · exact h.2.1 (Nat.mul_le_mul_right _ hj) _ (h.mult hv j)

theorem large (ha : ∀ i, Additive (C i))
    (h : (𝔼 r : Fin m → I, cap Z (common C r (B*n))) ≤ 1/100000) :
    99/100 ≤ Cube.pr (fun r : Fin m → I => ∀ v, common C r n v → v ∈ safe Z B) := by
  let P := fun r : Fin m → I => ∀ v, common C r n v → v ∈ safe Z B
  have hi (r : Fin m → I) : 1 - (@ite ℝ (P r) (Classical.propDecidable _) 1 0) ≤
      1000 * cap Z (common C r (B*n)) := by
    split
    · rw [sub_self]; exact mul_nonneg (by norm_num) (cap_nn _ _)
    next hx =>
      have ht := not_le.mp (fun h' => hx (safe_of_cap ha h'))
      linarith
  have hg := expect_le_expect (s:=univ) (fun r _ => hi r)
  rw [expect_sub_distrib,Fintype.expect_const,← mul_expect,← Gowers.pr_expect P] at hg
  change 99/100 ≤ Cube.pr P
  linarith

#print axioms Input.iterate
#print axioms large
end Mask
end Cyclic.Orders.NearFour
end
