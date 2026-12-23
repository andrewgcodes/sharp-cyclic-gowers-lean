import OrdersVariableDefs
import OrdersDescentNPCandidates
import OrdersBracketForwardDefs
import OrdersShortAgreementRates
import ShortRank

/-! Encode all slot functions and their eventual corrections by one
bounded integer row and one member of the lower alphabet. -/
noncomputable section
namespace Cyclic.Orders.Agreement.RowReturn
open Finset Sharp
open Cube (pr pr_mono)
open scoped Classical BigOperators
set_option autoImplicit false
variable {k j d L n m r a b : ℕ} {H : Type} [AddCommGroup H] {η : ℝ}

abbrev R (d : ℕ) := Fin d → ℤ
abbrev Rows (k d : ℕ) (H : Type) := Params k H → Word k → R d

def read (P : Fin d → H → ℝ) : R d →+ (H → ℝ) :=
  AddMonoidHom.mk' (Denom.Exact.ev P)
    (by intro x y; simp only [Denom.Exact.ev,Pi.add_apply,add_smul,sum_add_distrib])

omit [AddCommGroup H] in
lemma read_at (P : Fin d → H → ℝ) (w : R d) (x : H) :
    read P w x = ∑ i, (w i : ℝ)*P i x := by
  change (∑ i, w i • P i) x = _
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply,zsmul_eq_mul]

def decode (u : Fin d → Freeze.Digit L) : R d := fun i => (u i).val

def catalog (L : ℕ) (S : Finset (H → ℝ)) (f : R d → H → ℝ) :=
  ((univ : Finset (Fin d → Freeze.Digit L)) ×ˢ S).image (fun t => f (decode t.1) + t.2)

def count (L : ℕ) := (L+2)*L + L

omit [AddCommGroup H] in
lemma catalog_card (hd : d ≤ L) {S : Finset (H → ℝ)} (hS : S.card ≤ 2^L)
    (f : R d → H → ℝ) : (catalog L S f).card ≤ 2^count L := by
  apply card_image_le.trans
  rw [card_product,card_univ,count,pow_add]
  exact Nat.mul_le_mul ((Freeze.card_rows L d).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hd))) hS

omit [AddCommGroup H] in
lemma listed {S : Finset (H → ℝ)} {f : R d → H → ℝ} {u : R d} {h : H → ℝ}
    (hu : ∀ i, |u i| ≤ (2:ℤ)^L) (hh : h ∈ S) :
    f u + h ∈ catalog L S f := by
  let t : Fin d → Freeze.Digit L := fun i => ⟨u i,mem_Icc.mpr (abs_le.mp (hu i))⟩
  exact mem_image.mpr ⟨(t,h),mem_product.mpr ⟨mem_univ _,hh⟩,rfl⟩

def input (L : ℕ) := count L + (L*L + L)

lemma catalog_np {S : Finset (H → ℝ)} {P : Fin d → H → ℝ}
    (hd : d ≤ L) (hp : ∀ i, NP j L (P i)) (hb : ∀ f ∈ S, NP (j-1) L f) :
    ∀ h ∈ catalog L S (read P), NP j (input L) h := by
  intro h hh
  obtain ⟨⟨z,f⟩,hz,rfl⟩ := mem_image.mp hh
  have hf := (hb _ (mem_product.mp hz).2).degree (Nat.sub_le j 1)
  have hg : NP j (d*L) (read P (decode z)) := by
    rw [show read P (decode z) = _ from funext (read_at P (decode z))]
    simpa only [Fintype.card_fin] using NP.combination hp (fun i => ((decode z i):ℝ))
  exact (hg.add hf).mono ((Nat.add_le_add_right (Nat.mul_le_mul_right _ hd) _).trans
    (Nat.le_add_left _ _))

def assigned (g : H → ℝ) (P : Fin d → H → ℝ) (z : Rows k d H)
    (f : Params k H → Word k → H → ℝ) (c : Params k H) :=
  alt (fun w => g (slot w c)) = ∑ w, (read P (z c w) + f c w) (slot w c)

lemma assign [Fintype H] {g : H → ℝ} {P : Fin d → H → ℝ} {S : Finset (H → ℝ)}
    (hu : η < 1) (h : pr (fun c : Params k H => ¬∃ (z : Word k → Fin d → ℤ)
      (f : Word k → H → ℝ), (∀ w i, |z w i| ≤ (2:ℤ)^L) ∧ (∀ w, f w ∈ S) ∧
      alt (fun w => g (slot w c)) =
        ∑ w, ((∑ i, (z w i:ℝ) * P i (slot w c)) + f w (slot w c))) ≤ η) :
    ∃ (z : Rows k d H) (f : Params k H → Word k → H → ℝ),
      (∀ c w i, |z c w i| ≤ (2:ℤ)^L) ∧ (∀ c w, f c w ∈ S) ∧
      pr (fun c => ¬assigned g P z f c) ≤ η := by
  let E := fun c : Params k H => ∃ (z : Word k → Fin d → ℤ) (f : Word k → H → ℝ),
    (∀ w i, |z w i| ≤ (2:ℤ)^L) ∧ (∀ w, f w ∈ S) ∧
    alt (fun w => g (slot w c)) =
      ∑ w, ((∑ i, (z w i:ℝ) * P i (slot w c)) + f w (slot w c))
  have he : pr (fun c => ¬E c) ≤ η := h
  have hpos : 0 < pr E := by rw [Cube.pr_not] at he; linarith
  obtain ⟨c₀,z₀,f₀,hz₀,hf₀,_⟩ := Cube.pr_exists hpos
  have hx (c : Params k H) : ∃ (z : Word k → R d) (f : Word k → H → ℝ),
      (∀ w i, |z w i| ≤ (2:ℤ)^L) ∧ (∀ w, f w ∈ S) ∧
      (E c → alt (fun w => g (slot w c)) = ∑ w, (read P (z w) + f w) (slot w c)) := by
    by_cases hc : E c
    · obtain ⟨z,f,hz,hf,he'⟩ := hc
      exact ⟨z,f,hz,hf,fun _ => by simpa only [Pi.add_apply,read_at] using he'⟩
    exact ⟨z₀,f₀,hz₀,hf₀,fun h' => (hc h').elim⟩
  choose z f hz hf hh using hx
  exact ⟨z,f,hz,hf,(pr_mono fun c hc he' => hc (hh c he')).trans he⟩

#print axioms assign
end Cyclic.Orders.Agreement.RowReturn
end
