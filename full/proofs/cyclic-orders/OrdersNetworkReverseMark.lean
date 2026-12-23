import OrdersNetworkReverseDefs

/-! Mark before eliminating the common weights. This ensures that the
exact cube density on the retained set can be recovered by reflecting
the original labels, even if all the intermediate patterns changed. -/

noncomputable section
namespace Cyclic.Orders.Agreement
open Finset Coefficients Denom.Exact
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false
variable {H : Type} [AddCommGroup H] {k j a b n L M d t : ℕ}
namespace Recovery
variable {A S : H → Prop} {q : H → ℝ}

variable [Fintype H]

def marking (k : ℕ) := 4*2^k

theorem mark (hn : 2 ≤ n) (h : eps n ≤ Cube.pr (exactCube (d:=k) A q)) :
    ∃ S : H → Prop, (∀ x, S x → A x) ∧
      eps (marking k*n) ≤ Cube.pr (exactCube (d:=k) S q) ∧
      ∀ {u : ℕ} (B : H → Prop), (∀ x, B x → S x) → eps u ≤ Cube.pr B →
        eps ((u+2*n)*2^k) ≤ Cube.pr (exactCube (d:=k) B q) := by
  let E := exactCube (d:=k) A q
  let S x := eps (2*n) ≤ Cube.pr (fun u => E (u,x))
  have hS : eps (2*n) ≤ Cube.pr S :=
    Return.many (fun x u => E (u,x)) (by omega : 1 ≤ n)
      (h.trans_eq (Completion.iso (Equiv.prodComm H (Fin k → H)) E).symm)
  have hr {u : ℕ} (B : H → Prop) (hB : ∀ x, B x → S x) (hp : eps u ≤ Cube.pr B) :
      eps ((u+2*n)*2^k) ≤ Cube.pr (exactCube (d:=k) B q) := by
    have hd : eps (u+2*n) ≤ Cube.pr (fun c : Params k H => E c ∧ B c.2) := by
      rw [← Completion.iso (Equiv.prodComm H (Fin k → H))]
      exact Return.join B (fun x v => E (v,x) ∧ B x) hp (fun x hx =>
        (hB x hx).trans (Cube.pr_mono fun _ he => ⟨he,hx⟩))
    rw [eps_pow]
    exact (pow_le_pow_left₀ (eps_pos _).le hd _).trans
      (Coefficients.reflect (k:=k) A B q (fun _ x => x = 0)
        (fun _ _ _ hx hy => by rw [hx,hy,sub_self]))
  refine ⟨S,?_,?_,hr⟩
  · intro x hx
    obtain ⟨u,hu⟩ := Cube.pr_exists ((eps_pos _).trans_le hx)
    simpa only [slot,Gowers.vertex_empty] using hu.1 ∅
  · rw [show marking k*n = (2*n+2*n)*2^k by unfold marking;ring]
    exact hr S (fun _ h => h) hS

def Reduced (k j L : ℕ) (A : H → Prop) (q : H → ℝ) :=
  (j = 0 → ∃ f, NP (k-1) L f ∧ ∀ x, A x → q x = f x) ∧
  (1 ≤ j → Layered k (j-1) L A q)

omit [Fintype H] in
lemma Reduced.mono (h : Reduced k j L A q) (hl : L ≤ M) : Reduced k j M A q := by
  refine ⟨fun hz => ?_,fun hj => layered_increase (h.2 hj) hl⟩
  obtain ⟨f,hf,he⟩ := h.1 hz
  exact ⟨f,hf.mono hl,he⟩

def Capture (k j a b : ℕ) : Prop :=
  ∃ C : ℕ, 1 ≤ C ∧ ∀ L : ℕ, 2 ≤ L → ∃ P : ℕ, ∀ {n p : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → 2 ≤ n → n ≤ L → ∀ (A : Domain p a b → Prop) (q : Domain p a b → ℝ),
    eps n ≤ Cube.pr (exactCube (d:=k) A q) → Layered k j L A q →
    ∃ S : Domain p a b → Prop, (∀ x, S x → A x) ∧
      eps (C*n) ≤ Cube.pr S ∧ Reduced k j (L^C) S q

theorem step (hp : 1 ≤ j) (h : Capture k j a b) : Step k j a b := by
  obtain ⟨C,hC,hcap⟩ := h
  let u := marking k
  have hu : 1 ≤ u := by change 0 < 4*2^k; positivity
  let v := (u+1)*C + (C*u+2)*2^k
  have hv : 1 ≤ v := (Nat.mul_pos (Nat.succ_pos u) hC).trans_le (Nat.le_add_right _ _)
  refine ⟨v,hv,?_⟩
  intro L hL
  obtain ⟨P,hP⟩ := hcap (L^(u+1)) (hL.trans (Nat.le_self_pow (by omega) _))
  refine ⟨P,?_⟩
  intro n p _ hpp hn hnl A q he hl
  obtain ⟨S,hS,hs,hr⟩ := mark hn he
  have hh : Layered k j L S q := by
    obtain ⟨N,T,hN,hT,heq⟩ := hl
    exact ⟨N,T,hN,hT,fun x hx => heq x (hS x hx)⟩
  obtain ⟨B,hB,h₀,h₁⟩ := hP hpp (hn.trans (Nat.le_mul_of_pos_left n hu))
    (product_budget hnl hL u) S q hs (layered_increase hh (Nat.le_self_pow (by omega) _))
  refine ⟨B,fun x hx => hS _ (hB x hx),?_,layered_increase (h₁.2 hp) ?_⟩
  · apply le_trans _ (hr B hB h₀)
    apply eps_le
    rw [show (C*(u*n)+2*n)*2^k = (C*u+2)*2^k*n by ring]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  · rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_add_right _ _)

theorem terminal (h : Capture k 0 a b) : Reverse k 0 a b := by
  obtain ⟨C,hC,hcap⟩ := h
  refine ⟨C,hC,?_⟩
  intro L hL
  obtain ⟨P,hP⟩ := hcap L hL
  refine ⟨P,?_⟩
  intro n p _ hp hn hnl A q he hl
  obtain ⟨S,hS,hs,hr⟩ := hP hp hn hnl A q he hl
  obtain ⟨g,hg,hq⟩ := hr.1 rfl
  exact ⟨g,hg,hs.trans (Cube.pr_mono fun x hx => ⟨hS x hx,hq x hx⟩)⟩

#print axioms mark
#print axioms step
#print axioms terminal
end Recovery
end Cyclic.Orders.Agreement
end
