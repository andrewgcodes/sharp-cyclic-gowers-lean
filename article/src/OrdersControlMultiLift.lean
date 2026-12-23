import OrdersControlMultiShell

/-! Simultaneous interpolation on each shell, followed by restriction to
an integer line through a prescribed point and the positive orthant. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Multi
open Nil Finset
open scoped Classical
set_option autoImplicit false
variable {a b d k m : ℕ} {G : Model d}

def bump (y : Shell b k → Vec d) (x : Vec b) := ∑ n, Bin.mon n.val x • y n

lemma bump_reg {y : Shell b k → Vec d} (hy : ∀ n, G.level k (y n)) :
    Reg G (bump y) := by
  intro i
  simp only [bump,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply (poly b).sum (f := fun n x => Bin.mon n.val x * y n i)
  intro n _
  by_cases h : G.w i < k
  · simp only [hy n i h,mul_zero]
    exact (poly b).const 0
  simp only [mul_comm _ (y n i)]
  exact (poly b).scale _ ((poly b).mono (n.property.le.trans (le_of_not_gt h)) (mon_deg n.val))

lemma interpolate {p : I b → Vec d} (hp : G.Polynomial p) (k : ℕ) :
    ∃ q, Reg G q ∧ ∀ j : A b, wt j < k → G.EquivMod (q (atN j)) (p (intOf j)) := by
  induction k with
  | zero => exact ⟨fun _ => 0, fun _ => (poly b).const 0, fun _ h => by omega⟩
  | succ k ih =>
    obtain ⟨q,hq,he⟩ := ih
    choose y hy hy' using next_shell hp hq he
    refine ⟨_,hq.mul (bump_reg hy),fun j hj => ?_⟩
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with h|h
    · let u : Shell b k := ⟨j,h⟩
      have e : bump y (atN j) = y u := by
        rw [bump,sum_eq_single u]
        · rw [mon_shell _ _ le_rfl,if_pos rfl,one_smul]
        · intro n _ hne
          rw [mon_shell _ _ (h.le.trans n.property.ge),if_neg (fun hn => hne (Subtype.ext hn)),
            zero_smul]
        · simp
      rw [e]
      exact hy' u
    have e : bump y (atN j) = 0 := by
      refine sum_eq_zero fun n _ => ?_
      have hl := h.trans_eq n.property.symm
      rw [mon_shell _ _ hl.le,if_neg (fun hn => hl.ne (congrArg wt hn.symm)),zero_smul]
    rw [e,G.mul_zero]
    exact he j h

lemma full_lift {p : I b → Vec d} (hp : G.Polynomial p) :
    ∃ q, Reg G q ∧ ∀ z, G.EquivMod (q (atZ z)) (p z) := by
  obtain ⟨q,hq,he⟩ := interpolate hp (G.step+1)
  have hall (k : ℕ) : ∀ j : A b, wt j < k → G.EquivMod (q (atN j)) (p (intOf j)) := by
    induction k with
    | zero => intro j h; omega
    | succ k ih =>
      intro j hj
      by_cases h : wt j < k
      · exact ih _ h
      by_cases hs : wt j < G.step+1
      · exact he _ hs
      obtain ⟨y,hy,hy'⟩ := next_shell hp hq ih ⟨j,by omega⟩
      simpa only [G.level_end (G.level_mono (by omega) hy), G.mul_zero] using hy'
  refine ⟨q,hq,fun z => ?_⟩
  let x : I b := fun i => (z i).toNat
  let h := x - z
  let l : ℤ →+ I b := {
    toFun := fun t => t • h
    map_zero' := zero_smul ℤ h
    map_add' := fun a c => add_smul a c h }
  have ho := (hp.comp_add l x).unique (hq.line x h) (fun j _ => by
    let r := x + (j : ℤ) • h
    let m : A b := fun i => (r i).toNat
    have er : r = intOf m := by
      ext i
      exact (Int.toNat_of_nonneg (show 0 ≤ r i from add_nonneg
        (Int.natCast_nonneg _) (show 0 ≤ (j:ℤ) * ((x i) - z i) from
          mul_nonneg (Int.natCast_nonneg _) (by dsimp [x]; omega)))).symm
    change G.EquivMod (q (atZ r)) (p r)
    rw [er,atZ_int]
    exact hall _ m (Nat.lt_succ_self _)) (-1)
  change G.EquivMod (q (atZ (x + (-1:ℤ) • h))) (p (x + (-1:ℤ) • h)) at ho
  simpa [h] using ho

lemma modular {M : ℕ} {f : (Fin b → ZMod M) → Vec d} (hf : G.Polynomial f) :
    ∃ q, Reg G q ∧ ∀ z : I b, G.EquivMod (q (atZ z)) (f (fun i => (z i : ZMod M))) := by
  let π : I b →+ (Fin b → ZMod M) := {
    toFun := fun z i => (z i : ZMod M)
    map_zero' := by ext; simp
    map_add' := by intros; ext; simp }
  have hp := hf.comp_add π 0
  simp only [zero_add] at hp
  exact full_lift hp

end Cyclic.Orders.Agreement.Multi
namespace Cyclic.Orders.Agreement
open Nil

theorem lift_orbit {M b d : ℕ} {G : Model d} {f : (Fin b → ZMod M) → Vec d}
    (hf : G.Polynomial f) :
    ∃ g : (Fin b → ℤ) → Vec d,
      (∀ x n, G.Curve (fun t : ℤ => g (x + t • n))) ∧
      (∀ j x h, G.Cube (a := j) (fun w => g (affine x h w))) ∧
      ∀ n, G.EquivMod (g n) (f (fun i => (n i : ZMod M))) := by
  obtain ⟨q,hq,he⟩ := Multi.modular hf
  exact ⟨fun z => q (Multi.atZ z), hq.line, fun _ => hq.cube, he⟩

#print axioms lift_orbit
end Cyclic.Orders.Agreement
end
