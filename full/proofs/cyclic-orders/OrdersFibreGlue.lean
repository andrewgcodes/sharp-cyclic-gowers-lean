import OrdersFibreSample

/-! Finite gluing at one arbitrary order. Only the geometric realization of
the arrays and the common-fibre distances are parameters here. -/
noncomputable section
namespace Cyclic.Orders.Fibre
open Finset Gowers Gowers.Glue Counting
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {p d k r : ℕ} [NeZero p] {H : Type} [AddCommGroup H] [Fintype H]

variable {m n C : ℕ} {τ ε γ J L : ℝ} {D : DistFn p (d+1) → Prop}

def arrays (D : DistFn p k → Prop) (m : ℕ) (L : ℝ) (G : X p k → ℝ) :=
  ∃ q : List (Frame p k m), q.length + 1 = 2^k ∧ (∀ a ∈ q, D a.ρ) ∧
    ∀ x y b, 0 ≤ b → near b q x y → |G x - G y| ≤ L*b

theorem glue (hn : 1 ≤ n) {h : d ≤ r}
    (hD : ∀ j < d+1, AxisInput h D C (stage C n j))
    (hp : ∀ j < d+1, collisionOK p r (stage C n j))
    (hγ : 0 ≤ γ) (hsmall : γ ≤ bit (stage C n (d+1))) (hτ : 0 < τ)
    (hJ : J*τ ≤ γ^2/4) (hpart : Partitions D (γ/2) J L)
    (hJ' : 0 ≤ J) (hL : 0 ≤ L) (hm : 0 < m) (hε : 0 ≤ ε)
    (hw : 4 / (τ^2 * count m) ≤ ε^2)
    (he : 2^(d+1) * ε ≤ bit (stage C n (d+1)) / 2)
    {f : ZMod p → ℝ} (hf : unit f) (hc : bit n ≤ energy (S (d := d+1) f)) :
    ∃ G : X p (d+1) → ℝ, unit G ∧ arrays D m (2^(d+1) * cost J L τ) G ∧
      bit (stage C n (d+1)+1) ≤ ip (S f) G := by
  obtain ⟨l,hlen,hmem,hg,hl⟩ := positive hn hD hp hγ hsmall hτ hJ hpart hf hc
  obtain ⟨q,G,hq,hd,hG,hlip,herr⟩ := compress l hg hm hτ hε hw hJ' hL (S_unit hf)
  have hq' : q.length = l.length := by simpa using congrArg List.length hq
  have hlen' : (l.length:ℝ) ≤ 2^(d+1) := by
    exact_mod_cast (show l.length ≤ 2^(d+1) by omega)
  refine ⟨G,hG,⟨q,by omega,hd,?_⟩,?_⟩
  · intro x y b hb ht
    apply (hlip x y b hb ht (fun i hi => (hi (hq.symm ▸ hmem i)).elim)).trans
    rw [hq']
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlen' (by unfold cost; positivity)) hb
  · have hr : err (word τ l (S f)) G ≤ (l.length * ε)^2 := by
      rwa [show err (word τ l (S f)) G = err G (word τ l (S f)) by
        simp only [err,energy,sub_sq_comm]]
    have hi := ip_error (S_unit hf) hr (by positivity)
    have he' := (mul_le_mul_of_nonneg_right hlen' hε).trans he
    rw [bit_succ]
    linarith only [hl,hi,he']

/-- Agreement and the orbit metric of §§C–D, at a single dyadic precision.
This is independent of the analytic test and can be applied before
any of the successive selections are made. -/
def DescriptorAt (h : d ≤ r) (D : DistFn p (d+1) → Prop) (c t : ℕ) :=
  ∀ (i : Fin (d+1)) (A : X p d → Prop) (ξ : X p d → ZMod p) (q : X p r → ℝ),
    Lifted (ξ ∘ front h) q →
    bit t ≤ Cube.pr (exactCube (d := r+1) (A ∘ front h) q) →
    ∃ B : X p r → Prop, (∀ b, B b → A (front h b)) ∧ bit (t*c) ≤ Cube.pr B ∧
      ∀ u : X p r, front h u = 0 → ∃ ρ, D ρ ∧
        ∀ a, B (extend h a + u) → ∀ y y',
          |cosine (ξ a) y - cosine (ξ a) y'| ≤ ρ (axis i a y) (axis i a y')

/-- Fixed-order geometric hypotheses. For one top arity r+1, use the same
padded agreement theorem for all smaller stages. -/
structure GeometryAt (r : ℕ) (D : Geometry) (T : Family) : Prop where
  mono : ∀ {p k A B : ℕ} [NeZero p] {ρ : DistFn p k}, D A ρ → A ≤ B → D B ρ
  descriptor : ∃ c : ℕ, ∀ t : ℕ, 2 ≤ t → ∃ P : ℕ,
    ∀ {p d : ℕ} [Fact (Nat.Prime p)], P ≤ p → 1 ≤ d → ∀ h : d ≤ r,
    DescriptorAt (p := p) h (D (t^c)) c t
  partitions : ∃ a : ℕ, ∀ {p d B : ℕ} [Fact (Nat.Prime p)] {ε : ℝ},
    1 ≤ d → d ≤ r → 2 ≤ B → bit B ≤ ε →
    Partitions (p := p) (k := d+1) (D B) ε (2^(B^a)) (2^(B^a))
  realizes : ∃ e : ℕ, ∀ {p d B m : ℕ} [Fact (Nat.Prime p)] {L : ℝ},
    1 ≤ d → d ≤ r → 2 ≤ B → 0 < m → m ≤ B → 0 ≤ L → L ≤ (2:ℝ)^B →
    ∀ {G : X p (d+1) → ℝ}, unit G → arrays (D B) m L G → RealTest T (B^e) G

/-- Only products, diagonal affine restrictions, and characters are
needed to descend to U² and restore the original complex function. -/
structure ProductAt (r : ℕ) (T : Family) : Prop where
  mono : ∀ {H : Type} [AddCommGroup H] {A B : ℕ} {F : H → ℂ}, T A F → A ≤ B → T B F
  conjugate : ∀ {p B : ℕ} [Fact (Nat.Prime p)] {F : ZMod p → ℂ},
    T B F → T B (fun x => conj (F x))
  character : ∃ e : ℕ, ∀ {p : ℕ} [Fact (Nat.Prime p)], ∀ ξ : ZMod p,
    T e (fun x => conj (chi ξ x))
  product : ∃ c : ℕ, ∀ {p d B : ℕ} [Fact (Nat.Prime p)], d+1 < p →
    1 ≤ d → d ≤ r → 2 ≤ B → ∀ {G : X p (d+1) → ℝ} {F : ZMod p → ℂ},
    RealTest T B G → unit G → T B F → Bdd F →
    ∀ (a : X p (d+1)) (b : Fin (copiesDiag (d+1)) → ZMod p),
      T (B^c) (fun x => (↑(diagonalProduct G a b x) : ℂ) * F x)

#print axioms glue
end Cyclic.Orders.Fibre
end
