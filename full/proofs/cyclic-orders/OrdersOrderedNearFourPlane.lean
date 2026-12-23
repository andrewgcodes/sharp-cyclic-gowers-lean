import OrdersOrderedNearFourBasic

/-! Put an unrestricted integer graph in a finite plane with a larger
modulus. The horizontal projection still lands in the original prime
field, and the counting argument uses this smaller kernel condition. -/
noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open Finset
open Cube (len pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n a c r s d : ℕ} {V G : Type}

namespace GraphLift
open U3Network U3.Lifts U3.Short U3.Predict
open scoped Pointwise

variable {m Q : ℕ} [NeZero p]

def entry (M : ℕ) (x : ZMod p) : ZMod (p*M) := x.val * (M : ZMod (p*M))

theorem entry_add (M : ℕ) (x y : ZMod p) :
    entry M (x+y) = entry M x + entry M y := by
  unfold entry
  rw [← add_mul,← Nat.cast_add]
  by_cases h : x.val + y.val < p
  · rw [ZMod.val_add_of_lt h]
  rw [ZMod.val_add_val_of_le (le_of_not_gt h),Nat.cast_add,add_mul,
    ← Nat.cast_mul p M,ZMod.natCast_self]
  simp

theorem plane (q : ZMod p → ℕ) :
    ∃ (Q : ℕ) (_ : NeZero Q) (h : p ∣ Q) (f : ZMod p → Plane Q),
      (∀ x, ZMod.castHom h (ZMod p) (f x).1 = x) ∧
      (∀ x, (f x).2.val = q x) ∧
      ∀ x y z w, x+y=z+w → q x + q y = q z + q w → f x + f y = f z + f w := by
  let N := univ.sup q
  let M := 1+p*N
  have hp : 0 < p := NeZero.pos _
  have hm : 1 ≤ M := Nat.le_add_right _ _
  have h0 : NeZero (p*M) := ⟨by positivity⟩
  refine ⟨p*M,h0,dvd_mul_right p M,fun x => (entry M x,(q x : ZMod (p*M))),?_,?_,?_⟩
  · intro x
    dsimp only [entry]
    rw [map_mul,map_natCast,map_natCast,ZMod.natCast_zmod_val]
    simp [M]
  · intro x
    have ht : q x ≤ N := le_sup (f := q) (mem_univ x)
    have ht' : N ≤ p*N := Nat.le_mul_of_pos_left _ hp
    have ht'' : M ≤ p*M := Nat.le_mul_of_pos_left _ hp
    change ((q x : ZMod (p*M))).val = q x
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by unfold M at *;omega)]
  · intro x y z w h1 h2
    exact Prod.ext (by dsimp;rw [← entry_add,← entry_add,h1])
      (by dsimp;rw [← Nat.cast_add,← Nat.cast_add,h2])

variable [NeZero Q] {B : Finset (Plane Q)}

omit [NeZero p] in
/-- A graph whose horizontal coordinate is read through a quotient. -/
theorem kernel_count (P : Patch c n B) (e : p ∣ Q) (a : ℕ) (hn : 2 ≤ n)
    (hi : Set.InjOn (fun x : Plane Q => ZMod.castHom e (ZMod p) x.1)
      (P.T : Set (Plane Q))) :
    (box (K p (.inl false) P.lat) ((Q:ℝ)/32)).ncard ≤ 2^(bound a c*n^2) := by
  let ρ := ZMod.castHom e (ZMod p)
  have hA := Cube.len_pos (P.nonempty.mono P.sub)
  have hp : 0 < (Q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  obtain ⟨o,ho⟩ := P.nonempty
  let T := P.T.image (fun x => x-o)
  have ht : len T = len P.T := by
    unfold T len
    rw [card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)]
  have htrans := translate_count (L := K p (.inl false) P.lat)
    (fun _ hu => P.lat_le hu.1) T (by
      intro θ hθ z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact P.arc θ hθ x hx o ho) (by
      intro u hu v hv x hx y hy he
      obtain ⟨x,hx₁,rfl⟩ := mem_image.mp hx
      obtain ⟨y,hy₁,rfl⟩ := mem_image.mp hy
      have he' := congrArg (fun z : Plane Q => ρ z.1) he
      have hu' : ρ (base u).1 = 0 := by rw [base,map_intCast]; exact hu.2
      have hv' : ρ (base v).1 = 0 := by rw [base,map_intCast]; exact hv.2
      simp only [Prod.fst_add,Prod.fst_sub,map_add,map_sub,hu',hv',zero_add,sub_left_inj] at he'
      exact congrArg (fun w => w-o) (hi hx₁ hy₁ he'))
  rw [ht] at htrans
  have h := count_loss (sq_pos_of_pos hp) (by positivity)
    (mul_nonneg (Nat.cast_nonneg _) (Cube.len_nonneg _)) P.large htrans
  let z : ℝ := (box (K p (.inl false) P.lat) ((Q:ℝ)/32)).ncard
  have hz : 0 ≤ z := Nat.cast_nonneg _
  have hz' := (mul_le_mul_of_nonneg_left P.mass hz).trans h
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hz'
  have h1 : z ≤ 4*((2:ℝ)^(c*n^2)*2^(c*n)) := by
    apply le_of_mul_le_mul_right _ hA
    exact hz'.trans_eq (by ring)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_ofNat]
  apply h1.trans
  rw [← pow_add]
  apply four_bound
  unfold bound
  have h2 : n ≤ n^2 := Nat.le_self_pow (by decide) n
  have h3 := Nat.mul_le_mul_left c h2
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

end GraphLift
end Cyclic.Orders.NearFour
end
