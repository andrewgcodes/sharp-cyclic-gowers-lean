import OrdersCoefficientsAxes

/-! A common-box theorem for line-rich arrays implies the height
induction. Faces use actual labels at all corners, including the anchor. -/
noncomputable section
namespace Cyclic.Orders.Coefficients
open Finset Sharp Denom.Exact Completion
open Return (Steps)
open Cube (pr)
open scoped Classical BigOperators
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {k n m d b t r : ℕ}

def CaptureAt (k C : ℕ) : Prop :=
  ∀ {n m d t : ℕ}, 2 ≤ n → n ≤ m → d ≤ m →
    ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
      (B : Balls V), Short.Lift.Stable B →
    ∀ (S : Steps k H → Prop) (f : Steps k H → V) (P : Fin d → V), symbols S f ≤ 2^m →
      eps n ≤ pr S → lines n (Thick B t (RBox m P)) S f →
      ∃ (T : Steps k H → Prop) (r : ℕ) (U : Fin r → V), (∀ x, T x → S x) ∧ eps (C*n) ≤ pr T ∧
        r ≤ m^C ∧ (∀ i, source S f P (U i)) ∧
        ∀ x, T x → Thick B (m^C*t) (RBox (m^C) U) (f x)

def Capture (k : ℕ) := ∃ C, 1 ≤ C ∧ CaptureAt k C

def Actual (A : H → Prop) (q : H → V) (S : Steps k H → Prop) (f : Steps k H → V) :=
  ∀ u, S u → ∃ y, inside A (u,y) ∧ f u = face q univ u y

variable {A : H → Prop} {q : H → V} {S : Steps k H → Prop} {f : Steps k H → V}
  {U : Fin r → V} {P : Fin d → V}

lemma Actual.alphabet (h : Actual A q S f) (hq : symbols A q ≤ 2^m) :
    symbols S f ≤ 2^(m*2^k) := by
  let L := (univ.filter A).image q
  let F := fun g : Word k → ↥L => alt (fun i => (g i).val)
  have hs : (univ.filter S).image f ⊆ univ.image F := by
    intro z hz
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hz
    obtain ⟨y,hy,he⟩ := h u (mem_filter.mp hu).2
    refine mem_image.mpr ⟨fun i => ⟨q (slot i (u,y)),mem_image.mpr
      ⟨_,mem_filter.mpr ⟨mem_univ _,hy i⟩,rfl⟩⟩,mem_univ _,?_⟩
    exact ((face_univ q u y).symm.trans he.symm)
  apply (card_le_card hs).trans
  apply card_image_le.trans
  rw [card_univ,Fintype.card_fun,Fintype.card_coe,Fintype.card_finset,Fintype.card_fin,pow_mul]
  exact Nat.pow_le_pow_left hq _

omit [Fintype H] in
lemma Actual.columns (h : Actual A q S f) (hs : ∀ i, source S f P (U i)) :
    ∃ W : Fin r → Fin (2^k) → V, (∀ i j, source A q P (W i j)) ∧
      ∀ i, IBox 0 (W i) (U i) := by
  have hh (i) : ∃ W : Fin (2^k) → V, (∀ j, source A q P (W j)) ∧ IBox 0 W (U i) := by
    rcases hs i with ⟨u,hu,he⟩|⟨j,hj⟩
    · obtain ⟨x,hx,hf⟩ := h u hu
      obtain ⟨W,hw,hb⟩ := alt_signed (fun w => q (slot w (u,x)))
      refine ⟨W,?_,?_⟩
      · intro j
        obtain ⟨w,hw⟩ := hw j
        exact Or.inl ⟨_,hx w,hw.symm⟩
      · rw [← he,hf,face_univ]
        exact hb
    · exact ⟨fun _ => U i,fun _ => Or.inr ⟨j,hj⟩,singleton_signed _ (by positivity)⟩
  choose W hw he using hh
  exact ⟨W,hw,he⟩

omit [Fintype H] [AddCommGroup H] [AddCommGroup V] in
lemma source_append {a : ℕ} {W : Fin a → V}
    (hu : ∀ i, source A q P (U i)) (hw : ∀ i, source A q P (W i)) :
    ∀ i, source A q P (Fin.append U W i) := by
  intro i
  induction i using Fin.addCases with
  | left i => rw [Fin.append_left]; exact hu i
  | right i => rw [Fin.append_right]; exact hw i

omit [Fintype H] [AddCommGroup H] [AddCommGroup V] in
lemma source_trans (h : ∀ i, source A q P (U i)) {v : V} (hv : source A q U v) :
    source A q P v := by
  rcases hv with hv|⟨i,rfl⟩
  · exact Or.inl hv
  · exact h i

theorem lower_faces {B : Balls V} {c : ℕ} (hn : 2 ≤ n) (hm : n ≤ m) (hd : d ≤ m)
    [Module ℚ V] (hB : Short.Lift.Stable B) (hc : CaptureAt k c) (hq : symbols A q ≤ 2^m)
    (h : eps n ≤ pr (event (k := k+1) A q (Thick B t (RBox m P)))) :
    let l := (m+1)*4 + m*2^k
    let w := l^c
    ∃ (r : ℕ) (W : Fin r → V), r ≤ m+w*2^k ∧ (∀ i, source A q P (W i)) ∧
      eps ((c*2+2)*n) ≤ pr (event (k := k) A q
        (Thick B ((1+w*4)*t) (RBox (m+w+1) W))) := by
  intro l w
  obtain ⟨S,f,hs,hf,he⟩ := atoms (by omega) h
  have ha : Actual A q S f := hf
  have hl : (m+1)*4 ≤ l := Nat.le_add_right _ _
  have hlines : lines (2*n) (Thick B (4*t) (RBox l P)) S f := by
    have h₁ := lines_face (combined B t m P) (P := S) (f := f) q (n := 2*n)
      (fun u hu => (he u hu).trans (Cube.pr_mono fun _ hx => to_combined hx.2))
    exact h₁.mono le_rfl (fun _ h => h) (fun _ h =>
      (from_combined h).mono le_rfl (fun _ hy => hy.mono hl))
  have hsy : symbols S f ≤ 2^l := (ha.alphabet hq).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  obtain ⟨T,r,U,ht,hT,hr,hU,hfit⟩ :=
    hc (by omega) (show 2*n ≤ l by omega) (by omega) B hB S f P hsy hs hlines
  obtain ⟨Y,hy,hY⟩ := ha.columns hU
  let W := Fin.append P (flatten Y)
  refine ⟨_,W,Nat.add_le_add hd (Nat.mul_le_mul_right _ hr),
    source_append (fun i => Or.inr ⟨i,rfl⟩) (fun _ => hy _ _),?_⟩
  rw [show (c*2+2)*n = c*(2*n)+2*n by ring]
  apply Return.join T (fun u x => event A q (Thick B ((1+w*4)*t) (RBox (m+w+1) W)) (u,x)) hT
  intro u hu
  have hh : Thick B (w*(4*t)) (RBox w (flatten Y)) (f u) :=
    (hfit u hu).mono le_rfl (fun _ => signed_subst hY)
  refine (he u (ht u hu)).trans (Cube.pr_mono ?_)
  intro x hx
  refine ⟨hx.1,?_⟩
  have hsum := thick_pair hx.2 hh
  rw [sub_add_cancel,face_univ,show t+w*(4*t) = (1+w*4)*t by ring] at hsum
  exact hsum

#print axioms lower_faces
end Cyclic.Orders.Coefficients
end
