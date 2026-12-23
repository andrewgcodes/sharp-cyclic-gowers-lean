import OrdersScaledPrivateWord
import OrdersNetworkNearFourNoise

/-! Charge information relative to the initial noise.
The entropy of a real error discretization is not a cost of the
private lists. -/
noncomputable section
namespace Cyclic.Orders.Joint.Smoothed
open Finset Denom.Exact
open Cyclic.Orders.NearFour
open Cyclic.Orders.NearFour.Mask
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
variable {P Q Z X : Law G} {s u : G → Prop} {m n : ℕ} {ε : ℝ}
variable {B T : ℕ} {Z₀ : Law G} {L : ℝ} {C : I → ℕ → G → Prop} {Y : I → Law G}

section
theorem greedy_relative {C : ℕ → G → Prop} (Z : Law G) (hC : Mask.Additive C) (r B : ℕ) (he : 0 < ε)
    (h : ∀ X, Supported X (C (B*r)) → Z.cost X < (B:ℝ)*ε) :
    ∃ X, Supported X (C (B*r)) ∧ cap (Z.conv X) (C r) ≤ ε := by
  by_contra! hfail
  have raise (m : ℕ) (hm : m ≤ B) :
      ∃ X, Supported X (C (m*r)) ∧ (m:ℝ)*ε ≤ Z.cost X := by
    induction m with
    | zero => exact ⟨_,support_zero (hC.1 _),by simpa using Z.cost_nonneg (Law.pure 0)⟩
    | succ m ih =>
      obtain ⟨X,hX,hstep⟩ := ih (by omega)
      have hinc : ∃ Y, Supported Y (C r) ∧ ε < (Z.conv X).cost Y := by
        by_contra! he'
        exact (hfail X (fun x hx => hC.2.1 (Nat.mul_le_mul_right r (by omega : m ≤ B))
          x (hX x hx))).not_ge (cap_le he.le he')
      obtain ⟨Y,hY,hi⟩ := hinc
      rw [Nat.succ_mul]
      refine ⟨X.conv Y,support_conv hX hY (fun _ _ => hC.2.2),?_⟩
      rw [Nat.cast_succ,add_mul,one_mul]
      unfold Law.cost at hstep hi ⊢
      rw [← Law.conv_assoc]
      linarith
  obtain ⟨X,hX,hm⟩ := raise B le_rfl
  exact (h X hX).not_ge (hm)

structure Seed (C : I → ℕ → G → Prop) (Y : I → Law G) (Z₀ : Law G)
    (B T : ℕ) (ε : ℝ) : Prop where
  add : ∀ i, Mask.Additive (C i)
  pos : 0 < ε
  bounded : ∀ i X, Supported X (C i (B*T)) → Z₀.cost X < (B:ℝ)*ε
  mask : ∀ i, cap (Z₀.conv (Y i)) (C i T) ≤ ε

lemma Seed.step (h : Seed C Y Z₀ B T ε) (hZ : ∃ U, Z = Z₀.conv U)
    (hs : Settled Y B L ε Z) (hn : n ≤ T) (r : Fin (m+1) → I) :
    (𝔼 i, cap Z (common C (Fin.cons i r) n)) ≤
      cap Z (common C r (B*(B*n))) / L + 3*ε := by
  have hc := common_add h.add r
  obtain ⟨X,hx,hmask⟩ := greedy_relative Z hc n B h.pos (fun X hX =>
    (show Z.cost X ≤ Z₀.cost X by
      obtain ⟨U,rfl⟩ := hZ
      exact Law.diminish _ _ _).trans_lt
      (h.bounded (r 0) X (fun x hu => (h.add _).2.1 (Nat.mul_le_mul_left _ hn) x (hX x hu 0))))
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
  unfold Mask.phi at hr
  linarith only [hr]

omit [Fintype I] in
lemma Seed.first (h : Seed C Y Z₀ B T ε) (hZ : ∃ U, Z = Z₀.conv U)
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


#print axioms greedy_relative
#print axioms Seed.first
#print axioms Seed.step
end

/-! Condition on successful tuples once. Every law
supported on their full common set of words has a small
information increment. -/
section
variable [Nonempty I]
lemma Seed.iterate (h : Seed C Y Z₀ B T ε) (hZ : ∃ U, Z = Z₀.conv U)
    (hs : Settled Y B L ε Z) (hL : 2 ≤ L) (hb : 1 ≤ B)
    (hn : B^(2*m)*n ≤ T) :
    (𝔼 r : Fin (m+1) → I, cap Z (common C r n)) ≤ Mask.phi Y Z₀ / L^m + 6*ε := by
  have hpos : 0 < L := by linarith
  induction m generalizing n with
  | zero =>
    simp only [mul_zero,pow_zero,one_mul,div_one] at hn ⊢
    rw [average_cons]
    apply expect_le univ_nonempty
    intro r _
    apply (expect_le_expect (fun i _ => h.first hZ hn (Fin.cons i r))).trans
    simp only [Fin.cons_zero,expect_add_distrib,Fintype.expect_const,Mask.phi]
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

theorem excellent
    (h : (𝔼 r : Fin m → I, cap Z (common C r n)) ≤ 1/100000) :
    99/100 ≤ Cube.pr (fun r : Fin m → I => cap Z (common C r n) ≤ 1/1000) := by
  let P := fun r : Fin m → I => cap Z (common C r n) ≤ 1/1000
  have hi (r : Fin m → I) : 1 - (@ite ℝ (P r) (Classical.propDecidable _) 1 0) ≤
      1000 * cap Z (common C r n) := by
    split
    · rw [sub_self]; exact mul_nonneg (by norm_num) (cap_nn _ _)
    next hx =>
      have ht : 1/1000 < cap Z (common C r n) := not_le.mp hx
      linarith
  have hg := expect_le_expect (s:=univ) (fun r _ => hi r)
  rw [expect_sub_distrib,Fintype.expect_const,← mul_expect,← Gowers.pr_expect P] at hg
  change 99/100 ≤ Cube.pr P
  linarith


#print axioms Seed.iterate
#print axioms excellent
end

end Cyclic.Orders.Joint.Smoothed
end
