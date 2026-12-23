import OrdersNetworkNearFourPotential

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
namespace Mask
variable {P Q Z X : Law G} {s u : G → Prop} {m n : ℕ} {ε : ℝ}

variable {B T : ℕ} {Z₀ : Law G} {L : ℝ} {C : I → ℕ → G → Prop} {Y : I → Law G}

structure Input (C : I → ℕ → G → Prop) (Y : I → Law G) (Z₀ : Law G)
    (B T : ℕ) (ε : ℝ) : Prop where
  add : ∀ i, Additive (C i)
  pos : 0 < ε
  bounded : ∀ i X, Supported X (C i (B*T)) → X.H < (B:ℝ)*ε
  mask : ∀ i, cap (Z₀.conv (Y i)) (C i T) ≤ ε

def common (C : I → ℕ → G → Prop) (r : Fin m → I) (n : ℕ) (x : G) : Prop :=
  ∀ j, C (r j) n x

omit [Fintype G] [Fintype I] in
lemma common_add (ha : ∀ i, Additive (C i)) (r : Fin m → I) :
    Additive (common C r) :=
  ⟨fun n j => (ha (r j)).1 n,fun h x hx j => (ha _).2.1 h x (hx j),
   fun hx hy j => (ha _).2.2 (hx j) (hy j)⟩

lemma Input.step (h : Input C Y Z₀ B T ε) (hZ : ∃ U, Z = Z₀.conv U)
    (hs : Settled Y B L ε Z) (hn : n ≤ T) (r : Fin (m+1) → I) :
    (𝔼 i, cap Z (common C (Fin.cons i r) n)) ≤
      cap Z (common C r (B*(B*n))) / L + 3*ε := by
  have hc := common_add h.add r
  obtain ⟨X,hx,hmask⟩ := greedy Z hc n B h.pos (fun X hX =>
    h.bounded (r 0) X (fun x hu => (h.add _).2.1 (Nat.mul_le_mul_left _ hn) x (hX x hu 0)))
  have hr := hs X _ (cap_nn Z (common C r (B*(B*n)))) (fun l _ hl =>
    le_cap Z (fun x hu => hc.2.1 (Nat.mul_le_mul_right _ hl) _ (power_support hc hx l _ hu)))
  have hp (i : I) : cap Z (common C (Fin.cons i r) n) ≤
      Z.cost (Y i) - (Z.conv X).cost (Y i) + 2*ε := by
    apply cap_le (add_nonneg (sub_nonneg.mpr (Law.diminish _ _ _)) (by have := h.pos; positivity))
    intro A hA
    have ht : (Z.conv X).cost A ≤ ε := by
      apply le_trans _ hmask
      exact le_cap _ (fun x hu j => by simpa only [Fin.cons_succ] using hA x hu j.succ)
    have hu : (Z.conv (Y i)).cost A ≤ ε := by
      obtain ⟨U,he⟩ := hZ
      rw [he,Law.conv_assoc,Law.conv_comm U,← Law.conv_assoc]
      apply (Law.diminish _ _ _).trans
      apply le_trans _ (h.mask i)
      apply le_cap
      intro x hv
      apply (h.add i).2.1 hn
      simpa only [Fin.cons_zero] using hA x hv 0
    linarith only [gain Z X (Y i) A,ht,hu]
  have : Nonempty I := ⟨r 0⟩
  apply (expect_le_expect (fun i _ => hp i)).trans
  rw [expect_add_distrib,expect_sub_distrib,Fintype.expect_const]
  unfold phi at hr
  linarith only [hr]

omit [Fintype I] in
lemma Input.first (h : Input C Y Z₀ B T ε) (hZ : ∃ U, Z = Z₀.conv U)
    (hn : n ≤ T) (r : Fin 1 → I) :
    cap Z (common C r n) ≤ Z₀.cost (Y (r 0)) + ε := by
  let i := r 0
  apply cap_le (add_nonneg (Law.cost_nonneg _ _) h.pos.le)
  intro X hx
  obtain ⟨U,rfl⟩ := hZ
  apply (Law.diminish _ _ _).trans
  have hi : (Z₀.conv (Y i)).cost X ≤ ε :=
    (le_cap _ (fun x hX => (h.add i).2.1 hn x (hx x hX 0))).trans (h.mask i)
  change _ ≤ Z₀.cost (Y i) + ε
  have he := (Z₀.conv X).cost_nonneg (Y i)
  unfold Law.cost at he hi ⊢
  rw [Law.conv_assoc,Law.conv_comm X,← Law.conv_assoc] at he
  linarith

#print axioms Input.step
#print axioms Input.first
end Mask
end Cyclic.Orders.NearFour
end
