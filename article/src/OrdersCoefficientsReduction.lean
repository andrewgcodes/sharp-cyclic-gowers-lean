import OrdersCoefficientsRemove

/-! The ordered total-chain theorem suffices, with no auxiliary
arithmetic hypotheses on the domain and only a single stable cost. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact Ordered Reduction
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {k : ℕ}

theorem capture_step (h : ChainReturn k) (hrem : ∃ c : ℕ, 1 ≤ c ∧ RemoveAt k c) :
    Capture k := by
  obtain ⟨a,ha,hfit⟩ := fit k
  obtain ⟨b,hb,hchain⟩ := h
  obtain ⟨c,hc,hremove⟩ := hrem
  obtain ⟨e,he⟩ := Reduction.growth k a b c
  let C := c*(b*a)+e+1
  refine ⟨C,by unfold C; omega,?_⟩
  intro n m d t hn hm hd H V _ _ _ _ B hB S f P hsy hS hf
  let l := size k a m
  have hal : a*n ≤ l :=
    Nat.mul_le_mul (Nat.le_add_right _ _) hm
  have ham : m ≤ l := Nat.le_mul_of_pos_left _ (by positivity : 0 < a+3^k)
  have hgn : n ≤ a*n := Nat.le_mul_of_pos_left _ ha
  let A := (univ.filter S).image f
  have hA (x) (hx : S x) : f x ∈ A := mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  have hl : lines n ((combined B t l P).near 1) S f :=
    hf.mono le_rfl (fun _ h => h) (fun _ h =>
      to_combined (h.mono le_rfl (fun _ hy => hy.mono ham)))
  obtain ⟨F,hF,hpr,hmem⟩ := hfit hn _ _ _ _ hS hl hA
  have hval : symbols (fun _ => True) F ≤ 2^l := by
    unfold symbols
    refine le_trans ?_ ((alphabet_card A k).trans ?_)
    · apply card_le_card
      intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      exact hmem x
    apply (Nat.pow_le_pow_left (show A.card ≤ 2^m from hsy) (3^k)).trans
    rw [← pow_mul,mul_comm m]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
  obtain ⟨r,U,g,hr,hu,hg,hU⟩ := hchain (hn.trans hgn) hal (hd.trans ham) B hB F P hval hF
  have hgen (i) : U i ∈ alphabet A k ∨ ∃ j, P j = U i := by
    rcases hu i with ⟨x,_,heq⟩|hx
    · rw [← heq]; exact Or.inl (hmem x)
    · exact Or.inr hx
  have herr (x) (hx : x ∈ A) : ∃ y, S y ∧ f y = x := by
    obtain ⟨y,hy,heq⟩ := mem_image.mp hx
    exact ⟨y,(mem_filter.mp hy).2,heq⟩
  obtain ⟨Y,hY,hy⟩ := alphabet_provenance herr hgen
  let w := width k a b m
  let M := big k a b m
  let J := b*a
  let W := Fin.append P (flatten Y)
  let T := fun x => S x ∧ F x = f x
  have hJN : a*n ≤ J*n := by
    unfold J
    rw [mul_assoc]
    exact Nat.le_mul_of_pos_left _ hb
  have hJM : J*n ≤ M :=
    (Nat.mul_le_mul_left J hm).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hm' : m+w*3^k ≤ M :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hM : m ≤ M := (Nat.le_add_right _ _).trans hm'
  have hd' : d+r*3^k ≤ M := (Nat.add_le_add hd (Nat.mul_le_mul_right _ hr)).trans hm'
  have hw : w ≤ M := Nat.le_add_left _ _
  have hw' : 0 < w := pow_pos (by omega : 0 < l) _
  have hlines : lines (J*n) (Thick B (w*t) (RBox M W)) T f := by
    refine hf.mono (by omega) (fun _ h => h.1) ?_
    exact fun _ h => h.mono (Nat.le_mul_of_pos_left _ hw')
      (fun _ hy => (hy.left _).mono hM)
  have h₁ (x) (hx : T x) : Thick B (w*t) (RBox M W) (f x - g x) := by
    rw [← hx.2]
    have hh : Thick B (w*t) (RBox w (flatten Y)) (F x-g x) :=
      (hU x).mono le_rfl (fun _ h => signed_subst hy h)
    exact (thick_right P hh).mono le_rfl (fun _ h => h.mono hw)
  have h₂ : symbols T f ≤ 2^M := (symbols_mono (fun _ h => h.1)).trans
    (hsy.trans (Nat.pow_le_pow_right (by decide) hM))
  have h₃ : ∀ i, source S f P (W i) :=
    source_append (fun i => Or.inr ⟨i,rfl⟩) (fun _ => hY _ _)
  rw [← mul_assoc] at hg
  obtain ⟨r',Z,hZ,hz,hcap⟩ := hremove (by omega) hJM hd' B hB T f g W (source S f P)
    h₂ h₃ (fun x hx => Or.inl ⟨x,hx.1,rfl⟩) ((eps_le hJN).trans hpr) hlines hg h₁
  have hbgt : M^c*w ≤ m^C := (he _ (by omega)).trans
    (Nat.pow_le_pow_right (by omega) (by unfold C; omega))
  have hmC := (Nat.le_mul_of_pos_right (M^c) hw').trans hbgt
  rw [← mul_assoc] at hcap
  refine ⟨_,r',Z,fun _ h => h.1.1,
    (eps_le (Nat.mul_le_mul_right _ (by unfold C J; omega))).trans hcap,hZ.trans hmC,hz,?_⟩
  intro x hx
  exact hx.2.mono (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hbgt)
    (fun _ h => h.mono hmC)

theorem capture_of_chain (h : ∀ j, 1 < j → j ≤ k → ChainReturn j) : Capture k := by
  induction k with
  | zero => exact capture_zero
  | succ k ih =>
    by_cases hk : k = 0
    · subst k; exact capture_one
    exact capture_step (h _ (by omega) le_rfl)
      (remove (ih fun j hj h' => h j hj (by omega)))

theorem all_heights (h : ∀ k, 1 < k → ChainReturn k) (k : ℕ) :
    RationalHeight (k+1) ∧ IntegralHeight (k+1) := by
  have hr : RationalHeight (k+1) :=
    height_of_capture fun _ _ => capture_of_chain (fun _ hj _ => h _ hj)
  exact ⟨hr,integral_of_rational hr⟩

#print axioms capture_step
#print axioms all_heights
end Cyclic.Orders.Coefficients
end
