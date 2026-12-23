import Network
import ShortLiftChar

/-! Dense lifts have a short integral span. The reachability estimate uses
only translates of the dense set, so no choice of a shortest path is needed. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Network.Dilation
open Counting
open Cube (values defects len pr)
set_option autoImplicit false

variable {H G V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [AddCommGroup V]
variable {d k r n m T p e : ℕ} {B : ℚ}

abbrev Q (d : ℕ) := Fin d → ℚ
abbrev Tor (d : ℕ) := Fin d → AddCircle (1:ℚ)
abbrev Read (d : ℕ) (V : Type) [AddCommGroup V] [Module ℚ V] := Q d →ₗ[ℚ] V

def res (d : ℕ) : Q d →+ Tor d :=
  AddMonoidHom.mk' (fun x i => (x i : AddCircle (1:ℚ))) (by
    intro x y
    funext i
    exact AddCircle.coe_add _ _ _)

def Bound (B : ℚ) (x : Q d) := ∀ i, |x i| ≤ B
def Integral (x : Q d) := res d x = 0

variable {A : Finset H} {χ : H →+ Tor d} {W : Space d} {x y : Q d} {C : ℚ}

lemma integral_iff : Integral x ↔ ∀ i, ∃ z : ℤ, x i = (z : ℚ) := by
  simp only [Integral,funext_iff,Pi.zero_apply,← Short.Lift.int_iff]
  rfl

lemma integral_vec (hx : Integral x) : ∃ c : Vec d, x = rat c := by
  choose c hc using integral_iff.mp hx
  exact ⟨c,funext hc⟩

lemma bound_rat_iff {c : Vec d} : Bound n (rat c) ↔ Small n c := by
  unfold Bound rat Small
  apply forall_congr'
  intro i
  rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
  exact Nat.cast_le

lemma Bound.mono (h : Bound B x) (h' : B ≤ C) : Bound C x :=
  fun i => (h i).trans h'

lemma Bound.add (hx : Bound B x) (hy : Bound C y) : Bound (B+C) (x+y) :=
  fun i => (abs_add_le _ _).trans (add_le_add (hx i) (hy i))

lemma Bound.sub (hx : Bound B x) (hy : Bound C y) : Bound (B+C) (x-y) :=
  fun i => (abs_sub _ _).trans (add_le_add (hx i) (hy i))

def reach (χ : H →+ Tor d) (W : Space d) (B : ℚ) (m : ℕ) : Finset H :=
  univ.filter fun h => ∃ z ∈ W, Bound (m * B) z ∧ res d z = χ h

lemma mem_reach {h : H} : h ∈ reach χ W B m ↔ ∃ z ∈ W, Bound (m*B) z ∧ res d z = χ h :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma reach_mono (hb : 0 ≤ B) (h : n ≤ m) : reach χ W B n ⊆ reach χ W B m := by
  intro a ha
  obtain ⟨z,hz,h₁,h₂⟩ := mem_reach.mp ha
  exact mem_reach.mpr ⟨z,hz,h₁.mono (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hb),h₂⟩

lemma reach_zero : (0 : H) ∈ reach χ W B 0 :=
  mem_reach.mpr ⟨0,W.zero_mem,fun i => by simp,by simp⟩

def On (χ : H →+ Tor d) (W : Space d) (B : ℚ) (A : Finset H) :=
  ∀ a ∈ A, ∃ z ∈ W, Bound B z ∧ res d z = χ a

lemma reach_add (h : On χ W B A) {a b : H} (ha : a ∈ A) (hb : b ∈ reach χ W B n) :
    b + a ∈ reach χ W B (n+1) ∧ b - a ∈ reach χ W B (n+1) := by
  obtain ⟨x,hx,hbx,hex⟩ := mem_reach.mp hb
  obtain ⟨y,hy,hby,hey⟩ := h a ha
  have he : (n:ℚ) * B + B ≤ ((n+1:ℕ):ℚ) * B := by simp [add_mul]
  exact ⟨mem_reach.mpr ⟨x+y,W.add_mem hx hy,(hbx.add hby).mono he,by simp [hex,hey]⟩,
    mem_reach.mpr ⟨x-y,W.sub_mem hx hy,(hbx.sub hby).mono he,by simp [hex,hey]⟩⟩

lemma grow (hb : 0 ≤ B) (h : On χ W B A) (m : ℕ)
    (h' : ¬ reach χ W B (m+2) ⊆ reach χ W B (m+1)) :
    (reach χ W B m).card + A.card ≤ (reach χ W B (m+3)).card := by
  obtain ⟨b,hb',hn⟩ := not_subset.mp h'
  let f := fun a : H => b + a
  have hf : Function.Injective f := fun _ _ he => add_left_cancel he
  have hd : Disjoint (reach χ W B m) (A.image f) := by
    rw [disjoint_left]
    intro a ha he
    obtain ⟨t,ht,rfl⟩ := mem_image.mp he
    exact hn (by simpa only [f,add_sub_cancel_right] using (reach_add h ht ha).2)
  have hi : A.image f ⊆ reach χ W B (m+3) :=
    image_subset_iff.mpr (fun _ ha => (reach_add h ha hb').1)
  rw [← card_image_of_injective A hf,← card_union_of_disjoint hd]
  exact card_le_card (union_subset (reach_mono hb (by omega)) hi)

lemma stabilize (hb : 0 ≤ B) (h : On χ W B A) (ha : Fintype.card H ≤ T * A.card) :
    ∃ m ≤ 3*T+1, reach χ W B (m+1) ⊆ reach χ W B m := by
  by_contra! hbad
  have h₁ (i : ℕ) (hi : i ≤ T) : 1 + i * A.card ≤ (reach χ W B (3*i)).card := by
    induction i with
    | zero =>
      simp only [zero_mul,mul_zero,add_zero]
      exact card_pos.mpr ⟨0,reach_zero⟩
    | succ i ih =>
      have hg := grow hb h (3*i) (hbad (3*i+1) (by omega))
      rw [Nat.mul_succ,Nat.succ_mul,← add_assoc]
      exact (Nat.add_le_add_right (ih (by omega)) _).trans hg
  have ha' := (h₁ T le_rfl).trans (card_le_univ _)
  omega

def shortSpan (W : Space d) (L : ℚ) : Space d :=
  hull {c | Bound L (rat c) ∧ rat c ∈ W}

lemma span_contains {L : ℚ} (h : x ∈ W) (hb : Bound L x) (hi : Integral x) :
    x ∈ shortSpan W L := by
  obtain ⟨c,rfl⟩ := integral_vec hi
  exact mem_hull ⟨hb,h⟩

lemma shortSpan_le (W : Space d) (L : ℚ) : shortSpan W L ≤ W :=
  hull_le fun _ h => h.2


lemma kernel_at (hb : 0 ≤ B) (h : On χ W B A) (ha : Fintype.card H ≤ T * A.card)
    {a : H} (hx : x ∈ W) (hbx : Bound B x) (he : res d x = χ a) :
    x ∈ shortSpan W ((6*T+3)*B) := by
  obtain ⟨m,hm,hm'⟩ := stabilize hb h ha
  let L := shortSpan W ((6*T+3)*B)
  have h₀ : (2:ℚ)*m + 1 ≤ 6*T+3 := by exact_mod_cast (show 2*m+1 ≤ 6*T+3 by omega)
  have h₁ : (m:ℚ)*B + B + (m:ℚ)*B ≤ (6*T+3)*B := by
    linarith [mul_le_mul_of_nonneg_right h₀ hb]
  have lift (j : ℕ) : ∃ z ∈ W, Bound (m*B) z ∧ res d z = χ (j • a) ∧ j • x - z ∈ L := by
    induction j with
    | zero => exact ⟨0,W.zero_mem,fun i => by simpa using mul_nonneg (Nat.cast_nonneg m) hb,
        by simp,by simp⟩
    | succ j ih =>
      obtain ⟨z,hz,hbz,hez,hmem⟩ := ih
      have hj : (j+1) • a ∈ reach χ W B (m+1) := by
        refine mem_reach.mpr ⟨z+x,W.add_mem hz hx,(hbz.add hbx).mono (by simp [add_mul]),?_⟩
        rw [add_smul,one_smul,map_add,map_add,hez,he]
      obtain ⟨z',hz',hbz',hez'⟩ := mem_reach.mp (hm' hj)
      have hd : z+x-z' ∈ L := by
        apply span_contains (W.sub_mem (W.add_mem hz hx) hz') (((hbz.add hbx).sub hbz').mono h₁)
        rw [Integral,map_sub,map_add,he,hez,hez',add_smul,one_smul,map_add,sub_self]
      refine ⟨z',hz',hbz',hez',?_⟩
      rw [show (j+1) • x - z' = j • x - z + (z + x - z') by rw [add_smul,one_smul]; abel]
      exact L.add_mem hmem hd
  obtain ⟨z,hz,hbz,hez,hmem⟩ := lift (Fintype.card H)
  rw [card_nsmul_eq_zero,map_zero] at hez
  have hz' : z ∈ L := span_contains hz (hbz.mono (by
    linarith [show 0 ≤ (m:ℚ)*B from mul_nonneg (Nat.cast_nonneg _) hb])) hez
  have hmul := L.add_mem hmem hz'
  rw [sub_add_cancel,← Nat.cast_smul_eq_nsmul ℚ] at hmul
  exact (Submodule.smul_mem_iff L (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')).mp hmul

theorem kernel (hb : 0 ≤ B) (z : H → Q d) (χ : H →+ Tor d)
    (ha : Fintype.card H ≤ T * A.card)
    (hz : ∀ x ∈ A, z x ∈ W ∧ Bound B (z x) ∧ res d (z x) = χ x) :
    ∀ x ∈ A, z x ∈ shortSpan W ((6*T+3)*B) :=
  fun x hx => kernel_at hb (A := A) (χ := χ) (fun y hy => ⟨z y,hz y hy⟩) ha
    (hz x hx).1 (hz x hx).2.1 (hz x hx).2.2

/-- Dense residue form of the kernel lemma. No minimality of the ambient
finite subgroup is needed. -/
theorem kernel_span (D : Finset (Q d)) (G : AddSubgroup (Tor d)) [Fintype G]
    (hb : 0 ≤ B) (hD : ∀ x ∈ D, Bound B x) (hg : ∀ x ∈ D, res d x ∈ G)
    (ha : Fintype.card G ≤ T * (D.image (res d)).card) :
    let W := Submodule.span ℚ (↑D : Set (Q d))
    W = shortSpan W ((6*T+3)*B) := by
  let W := Submodule.span ℚ (↑D : Set (Q d))
  let A := univ.filter (fun y : G => (y : Tor d) ∈ D.image (res d))
  have him : A.image Subtype.val = D.image (res d) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hz).2
    · intro hy
      have h : y ∈ G := by
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        exact hg _ hx
      exact mem_image.mpr ⟨⟨y,h⟩,mem_filter.mpr ⟨mem_univ _,hy⟩,rfl⟩
  rw [← him,card_image_of_injective _ Subtype.val_injective] at ha
  have h : On G.subtype W B A := by
    intro y hy
    obtain ⟨x,hx,he⟩ := mem_image.mp (mem_filter.mp hy).2
    exact ⟨x,Submodule.subset_span hx,hD x hx,he⟩
  apply le_antisymm _ (shortSpan_le _ _)
  apply Submodule.span_le.mpr
  intro x hx
  exact kernel_at hb h ha (Submodule.subset_span hx) (hD x hx) (a := ⟨res d x,hg x hx⟩) rfl

#print axioms kernel
#print axioms kernel_span


theorem integral_basis {L : ℚ} (h : W = shortSpan W L) :
    ∃ k ≤ d, ∃ b : Fin k → Vec d,
      (∀ i, Bound L (rat (b i))) ∧ LinearIndependent ℚ (fun i => rat (b i)) ∧
      W = Submodule.span ℚ (Set.range (fun i => rat (b i))) := by
  let S := {c : Vec d | Bound L (rat c) ∧ rat c ∈ W}
  let v : ↥S → Q d := fun c => rat c
  have he : W = Submodule.span ℚ (Set.range v) := by
    unfold shortSpan hull at h
    rw [Set.image_eq_range] at h
    exact h
  obtain ⟨a,hs,hi⟩ := Short.select_basis v
  have hk := hi.fintype_card_le_finrank
  rw [Fintype.card_fin,Module.finrank_pi,Fintype.card_fin] at hk
  exact ⟨_,hk,fun i => (a i).1,fun i => (a i).2.1,hi,he.trans hs.symm⟩

#print axioms integral_basis

end Cyclic.Network.Dilation
end
