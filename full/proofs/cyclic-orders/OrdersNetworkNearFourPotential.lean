import OrdersNetworkNearFourGreedy

/-! Simultaneous entropy control for all convolution powers. We choose
an approximate minimum of the potential within the common budget.
Any update with a larger gain than its charge would still be feasible. -/

noncomputable section
namespace Cyclic.Orders.NearFour
open Finset Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I]
namespace Mask
variable {P Q Z X : Law G} {s u : G → Prop} {m n : ℕ} {ε : ℝ}



def phi (Y : I → Law G) (Z : Law G) := 𝔼 i, Z.cost (Y i)
lemma phi_nonneg (Y : I → Law G) (Z : Law G) : 0 ≤ phi Y Z :=
  expect_nonneg (fun _ _ => Law.cost_nonneg _ _)

def Settled (Y : I → Law G) (B : ℕ) (L ε : ℝ) (Z : Law G) : Prop :=
  ∀ X : Law G, ∀ R : ℝ, 0 ≤ R → (∀ m : ℕ, 1 ≤ m → m ≤ B → Z.cost (convPow X m) ≤ R) →
    phi Y Z ≤ phi Y (Z.conv X) + R/L + ε

theorem settle (Y : I → Law G) (B : ℕ) {L : ℝ} (hl : 0 < L) (he : 0 < ε)
    (Z₀ : Law G) :
    ∃ Z, (∃ U, Z = Z₀.conv U) ∧ Settled Y B L ε Z ∧
      ∀ m, 1 ≤ m → m ≤ B →
        (convPow Z m).H ≤ (convPow Z₀ m).H + L * phi Y Z₀ := by
  let ok := fun P => (∃ U, P = Z₀.conv U) ∧ ∀ m, 1 ≤ m → m ≤ B →
    (convPow P m).H + L * phi Y P ≤ (convPow Z₀ m).H + L * phi Y Z₀
  let S := phi Y '' {P | ok P}
  have hne : S.Nonempty :=
    ⟨_,Z₀,⟨⟨Law.pure 0,(conv_zero _).symm⟩,fun _ _ _ => le_rfl⟩,rfl⟩
  have hb : BddBelow S := by
    refine ⟨0,?_⟩
    rintro _ ⟨Z,_,rfl⟩
    exact phi_nonneg _ _
  obtain ⟨_,⟨Z,hZ,rfl⟩,hz⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S) he)
  change ok Z at hZ
  refine ⟨Z,hZ.1,?_,fun m hm hm' => le_trans (le_add_of_nonneg_right
    (mul_nonneg hl.le (phi_nonneg Y Z))) (hZ.2 m hm hm')⟩
  intro X R hR' hR
  by_contra! bad
  have hr : R < L * (phi Y Z - phi Y (Z.conv X)) := by
    rw [mul_comm,← div_lt_iff₀ hl]
    linarith
  have hx : ok (Z.conv X) := by
    obtain ⟨U,hU⟩ := hZ.1
    refine ⟨⟨U.conv X, by rw [hU,Law.conv_assoc]⟩,?_⟩
    intro m hm hm'
    have hs := (convPow_diminish Z (convPow X m) hm).trans (hR m hm hm')
    rw [convPow_conv]
    unfold Law.cost at hs
    linarith only [hs,hr,hZ.2 m hm hm']
  have hh : sInf S ≤ phi Y (Z.conv X) := csInf_le hb ⟨_,hx,rfl⟩
  linarith only [hh,hz,bad,div_nonneg hR' hl.le]

lemma gain (Z X Y V : Law G) :
    Z.cost V ≤ (Z.cost Y - (Z.conv X).cost Y) + (Z.conv Y).cost V + (Z.conv X).cost V := by
  have ht := Law.diminish (Z.conv V) X Y
  have hh := ((Z.conv X).conv Y).cost_nonneg V
  unfold Law.cost at *
  rw [Law.conv_assoc Z V X,Law.conv_comm V X,← Law.conv_assoc,
    Law.conv_assoc (Z.conv X) V Y,Law.conv_comm V Y,← Law.conv_assoc,
    Law.conv_assoc Z V Y,Law.conv_comm V Y,← Law.conv_assoc] at ht
  linarith

#print axioms settle
#print axioms gain
end Mask
end Cyclic.Orders.NearFour
end
