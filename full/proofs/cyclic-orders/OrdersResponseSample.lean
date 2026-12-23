import OrdersResponseUndo
import OrdersResponseDecompose

/-! Simultaneous partner shifts and their exact three pair responses.
The benefit of the common-neighbour restriction is retained even
when the partners are subject to an extra capacity event. -/
noncomputable section
namespace Cyclic.Orders.Joint.Response
open Finset
open NearFour (Freiman Separate)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

open Cube (pr)
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] {n k : ℕ}

def retained (n k : ℕ) :=
  (1/2:ℝ)*eps (64*n+2)^(k+1) * price n k^k

lemma price_pos (n k : ℕ) : 0 < price n k :=
  mul_pos (mul_pos (eps_pos _) (small_pos ..)) (mul_pos (eps_pos _) (eps_pos _))

theorem freeze {D : Point H → Prop} {N : Point H → Prop} [Nonempty (Subtype N)]
    (hn : eps (64*n+2) ≤ pr N)
    (W : (Fin k → Point H) → Prop)
    (h : 1/2 ≤ pr (fun z : Subtype N × (Fin k → Subtype N) =>
      W (fun i => z.2 i) ∧ ∀ i, partners D n k z.1 (z.2 i))) :
    ∃ a : Fin k → Free H, retained n k ≤ pr (fun t => W (fun i => t+movement (a i)) ∧
      ∀ i, Paired D (a i).1.1 (a i).1.2 (a i).2.1 (a i).2.2 t) := by
  let R := fun z : Point H × (Fin k → Point H) =>
    W z.2 ∧ ∀ i, partners D n k z.1 (z.2 i)
  have hR : (1/2:ℝ)*eps (64*n+2)^(k+1) ≤ pr R :=
    (mul_le_mul h (pow_le_pow_left₀ (eps_pos _).le hn _)
      (pow_nonneg (eps_pos _).le _) (Cube.pr_range _).1).trans (ambient (N:=N) R)
  let T := fun t (a : Fin k → Free H) => W (fun i => t+movement (a i)) ∧
    ∀ i, Paired D (a i).1.1 (a i).1.2 (a i).2.1 (a i).2.2 t
  have hT : retained n k ≤ pr (fun z : Point H × (Fin k → Free H) => T z.1 z.2) := by
    let J := fun (z : Point H × (Fin k → Point H)) (q : Fin k → Point (Point H)) =>
      R z ∧ ∀ i, join D z.1 (z.2 i) (q i)
    rw [← Ordered.pr_bij (exchange H k)]
    apply (mul_le_mul_of_nonneg_right hR (pow_nonneg (price_pos n k).le k)).trans
    refine le_trans (Cube.pr_partial R J ?_) (Cube.pr_mono ?_)
    · intro z hz
      have h₁ : price n k ^ k ≤ pr (fun q : Fin k → Point (Point H) =>
          ∀ i, join D z.1 (z.2 i) (q i)) := by
        apply le_trans _ (pr_all (fun i => join D z.1 (z.2 i))).ge
        simpa only [prod_const, card_univ, Fintype.card_fin] using
          (prod_le_prod (s:=univ) (f:=fun _ : Fin k => price n k)
            (fun _ _ => (price_pos n k).le) (fun i _ => join_mass (hz.2 i)))
      simpa only [J,hz,true_and] using h₁
    rintro ⟨⟨t,u⟩,q⟩ ⟨⟨hW,_⟩,hj⟩
    change T t (fun i => encode t (u i) (q i))
    exact ⟨by simpa only [moved] using hW,fun i => complete_word (hj i)⟩
  rw [Cube.pr_pair_rev T] at hT
  obtain ⟨a,_,ha⟩ := exists_max_image univ (fun a => pr (fun t => T t a)) univ_nonempty
  exact ⟨a,hT.trans (Law.avg_of_le _ fun b _ => ha b (mem_univ _))⟩

theorem responses (k : ℕ) {D : Point H → Prop} {F : Point H → V}
    (hf : Separate3 D F) (hD : eps n ≤ pr D) :
    ∃ N : Point H → Prop, ∃ _ : Nonempty (Subtype N),
      eps (64*n+2) ≤ pr N ∧ (∀ x, N x → D x) ∧
      ∀ W : (Fin k → Point H) → Prop,
        9/10 ≤ pr (fun z : Fin k → Subtype N => W (fun i => z i)) →
        ∃ (E : Point H → Prop) (v : Fin k → Point H) (R S T : Fin k → H → H → V),
          retained n k ≤ pr E ∧ (∀ a, E a → W (fun i => a + v i)) ∧
          (∀ i, Decomposition E F (v i) (R i) (S i) (T i)) ∧
          ∀ a, E a → ∀ i, D a ∧ D (a + v i) := by
  obtain ⟨N,inst,hN,hND,h⟩ := sample k hD
  refine ⟨N,inst,hN,hND,fun W hW => ?_⟩
  obtain ⟨a,ha⟩ := freeze (D:=D) (N:=N) hN W (h _ hW)
  let E := fun t => W (fun i => t+movement (a i)) ∧
    ∀ i, Paired D (a i).1.1 (a i).1.2 (a i).2.1 (a i).2.2 t
  choose R S T hT using fun i => decompose hf (E:=E)
    (c:=(a i).1.1) (d:=(a i).1.2) (c':=(a i).2.1) (d':=(a i).2.2) (fun _ ht => ht.2 i)
  refine ⟨E,fun i => movement (a i),R,S,T,ha,fun t ht => ht.1,hT,?_⟩
  intro t ht i
  have h := ht.2 i
  exact ⟨h.1 _ _ _ (by simp) (by simp) (by simp),
    h.2 _ _ _ (by simp [movement]) (by simp [movement]) (by simp [movement])⟩

#print axioms freeze
#print axioms responses
end Cyclic.Orders.Joint.Response
end
