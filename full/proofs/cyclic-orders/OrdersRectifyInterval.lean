import OrdersRectifyPrimitive

/-! Uniform interval rectification, including the endpoint.
No divisibility assumption is needed on the target group. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}

variable [NeZero M]

def unfurl (g : ZMod M → G) (b : G) (i : ℕ) :=
  g (i:ZMod M) + (i/M) • b

lemma count (i j : ℕ) :
    (i+j)/M = i/M + j/M + wrap (i:ZMod M) (j:ZMod M) := by
  have H := parts (i:ZMod M) (j:ZMod M)
  rw [← Nat.cast_add,ZMod.val_natCast,ZMod.val_natCast,ZMod.val_natCast] at H
  have e := Nat.mod_add_div i M
  have f := Nat.mod_add_div j M
  have g := Nat.mod_add_div (i+j) M
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne M))
  rw [mul_add,mul_add]
  omega

theorem exact_add (g : ZMod M → G) (b : G)
    (he : ∀ x y : ZMod M, g x + g y = g (x+y) + wrap x y • b) (i j : ℕ) :
    unfurl g b (i+j) = unfurl g b i + unfurl g b j := by
  unfold unfurl
  rw [count (M:=M),Nat.cast_add,add_smul,add_smul,add_add_add_comm (g (i:ZMod M)),he]
  abel

theorem integer (g : ZMod M → G) (b : G)
    (he : ∀ x y : ZMod M, g x + g y = g (x+y) + wrap x y • b) (i : ℕ) :
    unfurl g b i = i • unfurl g b 1 := by
  induction i with
  | zero =>
    have hh := exact_add g b he 0 0
    rw [Nat.zero_add] at hh
    rw [zero_smul]
    exact (add_left_cancel ((add_zero _).trans hh)).symm
  | succ i ih => rw [exact_add _ _ he,ih,succ_nsmul]

omit [NeZero M] in
theorem interval (h : Long π L) (f : ℕ → G) (hf : f 0 = 0)
    (hR : 8*R ≤ L) (ha : ∀ i j, i+j ≤ M → Close π R (f i+f j-f (i+j))) :
    ∃ b : G, M • b = f M ∧ ∀ i ≤ M, Close π (R+R) (f i-i • b) := by
  have hx : 0 ≤ R := by
    obtain ⟨z,hz,_⟩ := ha 0 0 (by omega)
    exact (norm_nonneg _).trans hz
  have hz : Close π (R+R) (0:G) := ⟨0,by rw [norm_zero];positivity,map_zero _⟩
  by_cases hM : M = 0
  · subst M
    refine ⟨0,by rw [zero_smul,hf],fun i hi => ?_⟩
    rwa [show i=0 by omega,hf,zero_smul,sub_zero]
  let _ : NeZero M := ⟨hM⟩
  obtain ⟨g,hg,he⟩ := correct h f hf hR ha
  let b := unfurl g (f M) 1
  have h₀ : g 0 = 0 := by simpa [unfurl] using integer g (f M) he 0
  have hm : M • b = f M := by
    unfold b
    rw [← integer _ _ he,unfurl,ZMod.natCast_self,Nat.div_self (by omega),h₀,one_smul,zero_add]
  refine ⟨b,hm,fun i hi => ?_⟩
  rcases hi.eq_or_lt with rfl|hlt
  · rwa [hm,sub_self]
  have e : i • b = g (i:ZMod M) := by
    unfold b
    rw [← integer _ _ he,unfurl,Nat.div_eq_of_lt hlt,zero_smul,add_zero]
  rw [e]
  simpa only [ZMod.val_natCast_of_lt hlt] using hg (i:ZMod M)

#print axioms interval
end Cyclic.Orders.Joint.Rectify
end
