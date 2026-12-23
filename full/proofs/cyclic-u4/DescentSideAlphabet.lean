import DescentSideEncode

/-! Lower and upper bounds for the actual number of distinct integer labels. -/
noncomputable section
namespace Cyclic.DescentSide
open Counting DescentSharp Finset
open scoped Classical
set_option autoImplicit false

variable {n b p : ℕ} {w : Index n → ℤ}

lemma fixed_left (hn : 1 ≤ n) (hb : 2 ≤ b) (hw : Separates b w) :
    ∃ X : Word n b, Function.Injective (fun y => label w (X,y)) := by
  let X : Word n b := fun _ => ⟨1,hb⟩
  refine ⟨X,?_⟩
  intro Y Z he
  have h := hw (fun _ => (X,Y)) (fun _ => (X,Z)) (by simp only [he])
  funext j
  have e := congrFun h (⟨0,hn⟩,j)
  simp only [tensorSum,term,digit,X,Nat.cast_one,one_mul,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] at e
  have hn' : (n:ℚ) ≠ 0 := by positivity
  exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ hn' e))

variable [NeZero b] [NeZero p]

theorem alphabet (hn : 1 ≤ n) (hb : 2 ≤ b) (hp : limit n b < p) (hw : Separates b w) :
    b^n ≤ Cyclic.symbols (domain n b p) (pull b w) ∧
      Cyclic.symbols (domain n b p) (pull b w) ≤ b^(n+n) := by
  obtain ⟨X,hX⟩ := fixed_left hn hb hw
  let S := domain n b p
  have hs : Cyclic.symbols (domain n b p) (pull b w) =
      (univ.image (fun t : S => pull b w t.val)).card := by
    refine (Cyclic.alphabet_size (domain n b p) (pull b w)).symm.trans ?_
    apply congrArg card
    ext t
    simp [S]
    exact ⟨fun ⟨a,h⟩ => ⟨a.val,a.property,h⟩,fun ⟨a,ha,h⟩ => ⟨⟨a,ha⟩,h⟩⟩
  rw [hs]
  constructor
  · have hc : b^n = (univ : Finset (Word n b)).card := by
      simp [Word]
    rw [hc]
    apply card_le_card_of_injOn (fun y => label w (X,y))
    · intro y _
      refine mem_image.mpr ⟨⟨encode p (X,y),domain_mem p _⟩,mem_univ _,?_⟩
      exact pull_encode hp w _
    · exact hX.injOn
  · apply card_image_le.trans
    rw [card_univ]
    let e : S ≃ Grid n b := (Equiv.ofInjective (encode p) (encode_injective hp)).symm
    exact (Fintype.card_congr e).le.trans (by simp [Grid,Word,pow_add])

#print axioms alphabet

end Cyclic.DescentSide
