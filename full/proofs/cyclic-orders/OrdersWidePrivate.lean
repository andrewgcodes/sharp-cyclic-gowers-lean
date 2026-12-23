import OrdersWideWord

/-! One list controls common values selected after
nine independent draws. The word and the error vector can be
different for every draw. -/
noncomputable section
namespace Cyclic.Orders.Joint.Wide
open Finset
open Denom.Exact (IBox)
open Cyclic.Orders.NearFour
open scoped Classical BigOperators
set_option autoImplicit false
variable {t b n A d d₀ : ℕ}


open NearFour.Exact.Spectral (boxBalls)
open Denom.Exact (ev enum)
open Ordered (Idx)
open Walks (factor₀ side radius₀ Palette)
open Menu (eval cost)
variable {m e k l : ℕ} {H I : Type} [AddCommGroup H] [Fintype H]
    [Fintype I] [Nonempty I] {P : Fin d → ℝ} {W : Fin d₀ → ℝ}

def tags (n : ℕ) := 10001*n+1+n+n

theorem private_rows (A : ℕ) (ha : 1 ≤ A) :
    ∃ C N : ℕ, 1 ≤ C ∧ ∀ {n d₀ e l : ℕ}, N ≤ n → 2 ≤ n → d₀ ≤ A*n^3 → e ≤ n → l ≤ n^2 →
    ∀ {I H : Type} [Fintype I] [Nonempty I] [Fintype H] [AddCommGroup H],
    Fintype.card H ≤ 2^(l+1) → ∀ (W : Fin d₀ → ℝ) (f : I → H → ℝ),
    (∀ i, Palette n (boxBalls e W) (f i)) →
    ∃ (g : I → Idx (tags n) → ℝ) (j : I → H → Idx (tags n))
      (r : ℕ) (U : Fin r → ℝ), r ≤ C*n^3 ∧
      99/100 ≤ Cube.pr (fun a : Fin 9 → I => ∀ v,
        (∀ i, ∃ (w : H → ℤ) (y : ℝ), cost w ≤ 2^(A*n) ∧ IBox (A*n) W y ∧
          eval (fun x => f (a i) x - g (a i) (j (a i) x)) w + y = v) →
        IBox n U v) := by
  let D := A + factor₀ + side + 4
  obtain ⟨C,N,hC,h⟩ := intersection 1 le_rfl D (by unfold D;omega)
  refine ⟨C*(1+A+factor₀),N,Nat.mul_pos hC (by omega),?_⟩
  intro n d₀ e l hN hn hd he hl I H _ _ _ _ hH W f hf
  choose g j P hP using fun i => row (show 1 ≤ n by omega) he hl hH (hf i)
  have h₀ : n^2 ≤ n^3 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₁ : factor₀*n^2 ≤ D*n^3 :=
    Nat.mul_le_mul (by unfold D;omega) h₀
  have h₂ : d₀ ≤ D*n^4 := hd.trans (Nat.mul_le_mul (by unfold D;omega)
    (Nat.pow_le_pow_right (by omega) (by decide)))
  obtain ⟨r,U,hr,hU⟩ := h hN hn le_rfl (by simp) h₁ h₂ P W
  refine ⟨g,j,r,U,hr.trans ?_,hU.trans (Cube.pr_mono ?_)⟩
  · rw [mul_assoc C]
    apply Nat.mul_le_mul_left
    rw [add_mul,add_mul,one_mul,mul_assoc factor₀,← pow_succ]
    exact Nat.add_le_add (Nat.add_le_add (Nat.one_le_pow _ _ (by omega)) hd) le_rfl
  intro a ha' v hv
  apply ha' v
  intro i
  obtain ⟨w,y,hw,hy,rfl⟩ := hv i
  have h₃ : A*n+side*n+1 ≤ D*n := by unfold D; simp only [add_mul];omega
  exact allowance (evaluate (hP _) hw) hy (by omega) h₃ (by omega)

#print axioms private_rows
end Cyclic.Orders.Joint.Wide
end
