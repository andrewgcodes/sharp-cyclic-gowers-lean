import OrdersCoordIdealCentral

/-! The rational filtration ideals in logarithmic coordinates. -/
noncomputable section
namespace Cyclic.Orders.Nil.Model
open Cyclic.Sharp.Vertical Module Finset
open scoped Classical
set_option autoImplicit false
variable {d e : ℕ} (G : Model d)

def layerQ (n : ℕ) : Submodule ℚ (VecQ d) where
  carrier := {x | ∀ i, G.w i < n → x i = 0}
  zero_mem' _ _ := rfl
  add_mem' := by
    intro x y hx hy i hi
    rw [Pi.add_apply,hx i hi,hy i hi,add_zero]
  smul_mem' := by
    intro r x hx i hi
    rw [Pi.smul_apply,hx i hi,smul_zero]

lemma mem_layerQ_rat (n : ℕ) (x : VecQ d) :
    x ∈ G.layerQ n ↔ ∀ i, G.w i < n → x i = 0 := Iff.rfl

theorem mem_layerQ (n : ℕ) (x : Vec d) :
    x ∈ realSpace (G.layerQ n) ↔ G.level n x := by
  constructor
  · intro hx i hi
    have h : realSpace (G.layerQ n) ≤ (LinearMap.proj i : Vec d →ₗ[ℝ] ℝ).ker := by
      apply realSpace_le
      intro z hz
      change (z i : ℝ) = 0
      rw [(G.mem_layerQ_rat n z).mp hz i hi,Rat.cast_zero]
    exact h hx
  intro hx
  rw [← unit_expansion x]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  by_cases hi : G.w i < n
  · rw [hx i hi,zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  rw [← realQ_unit]
  apply realSpace_mem
  intro j hj
  exact Pi.single_eq_of_ne (show j ≠ i from fun he => hi (he ▸ hj)) _

lemma log_mem_layerQ (n : ℕ) (x : Vec d) :
    G.log x ∈ realSpace (G.layerQ n) ↔ G.level n x := by
  rw [G.mem_layerQ,G.log_level]

theorem layerQ_ideal (n : ℕ) : G.ideal (G.layerQ n) :=
  G.ideal_of_normal (G.filtration n) (G.filtration_normal n) fun x => (G.log_mem_layerQ n x).symm

theorem layerQ_antitone : Antitone G.layerQ :=
  fun _ _ h _ hx i hi => hx i (hi.trans_le h)

@[simp] lemma layerQ_one : G.layerQ 1 = ⊤ :=
  top_unique (fun _ _ i hi => ((G.positive i).not_gt hi).elim)

lemma layerQ_end : G.layerQ (G.step+1) = ⊥ :=
  bot_unique fun _ hx => show _ = (0 : VecQ d) from
    funext fun i => hx i (Nat.lt_succ_of_le (G.degree i))

variable {G} {W : Submodule ℚ (VecQ d)}

namespace ideal
variable (h : G.ideal W)
include h

lemma mul_log {x y : Vec d} (hx : G.log x ∈ realSpace W) (hy : G.log y ∈ realSpace W) :
    G.log (G.mul x y) ∈ realSpace W := by
  rw [G.log_mul]
  exact h.mul_mem _ hx _ hy

lemma conj_log (t : Vec d) {x : Vec d} (hx : G.log x ∈ realSpace W) :
    G.log (G.mul (G.mul t x) (G.inv t)) ∈ realSpace W := by
  rw [G.log_mul,G.log_mul,G.log_inv]
  exact h.conj_mem _ _ hx

lemma comm_log {x : Vec d} (hx : G.log x ∈ realSpace W) (y : Vec d) :
    G.log (G.comm x y) ∈ realSpace W := by
  have hi : G.log (G.inv x) ∈ realSpace W := by rw [G.log_inv]; exact (realSpace W).neg_mem hx
  have he := h.mul_log hx (h.conj_log y hi)
  simpa only [comm,inv_prod,assoc] using he

end ideal

theorem ideal_of_log
    (hm : ∀ x y, G.log x ∈ realSpace W → G.log y ∈ realSpace W → G.log (G.mul x y) ∈ realSpace W)
    (hc : ∀ t x, G.log x ∈ realSpace W → G.log (G.mul (G.mul t x) (G.inv t)) ∈ realSpace W) :
    G.ideal W := by
  apply G.ideal_of_conj
  · intro x hx y hy
    exact hm (G.exp x) (G.exp y) (by rwa [G.log_exp]) (by rwa [G.log_exp])
  intro t x hx
  have h := hc (G.exp t) (G.exp x) (by rwa [G.log_exp])
  simpa only [logMul,exp_log,exp_neg] using h

#print axioms mem_layerQ
#print axioms layerQ_ideal
#print axioms ideal.comm_log
#print axioms ideal_of_log
end Cyclic.Orders.Nil.Model
