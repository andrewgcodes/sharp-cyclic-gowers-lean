import OrdersDropExactFourGraphDefs
import OrdersOrderedNearFourPlane

noncomputable section
namespace Cyclic.Orders.NearFour.Exact
open Finset U3Network Denom.Exact
open Cube (len pr)
open Sharp (eps)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false

variable {V : Type} [AddCommGroup V] {p Q d a n k l m b : ℕ}

lemma Covered.mono {P : Fin d → V} {A : Finset (ZMod p × V)}
    (hc : Covered k m A P) (hk : k ≤ l) (hm : m ≤ b) : Covered l b A P := by
  obtain ⟨T,hT,h⟩ := hc
  refine ⟨T,hT.trans hm,fun z hz => ?_⟩
  obtain ⟨t,ht,he,hh⟩ := h z hz
  exact ⟨t,ht,he,hh.mono hk⟩

lemma Covered.map [NeZero Q] {P : Fin d → V} {A : Finset (ZMod p × V)}
    (hc : Covered k m A P) (f : ZMod p →+ ZMod Q) (g : V →+ ZMod Q) (c : ZMod Q)
    (S : Finset (Plane Q)) (hs : ∀ z ∈ S, ∃ t ∈ A, z = (f t.1,g t.2+c)) :
    Covered k m S (fun i => g (P i)) := by
  obtain ⟨T,hT,h⟩ := hc
  refine ⟨T.image (fun t => (f t.1,g t.2+c)),card_image_le.trans hT,fun z hz => ?_⟩
  obtain ⟨u,hu,rfl⟩ := hs z hz
  obtain ⟨t,ht,he,w,hw,hh⟩ := h u hu
  refine ⟨_,mem_image_of_mem _ ht,congrArg f he,w,hw,?_⟩
  dsimp only
  rw [add_sub_add_right_eq_sub,←map_sub,hh]
  simp [ev,map_sum]

variable [NeZero p] [NeZero Q]

lemma GraphCover.map {P : Fin d → V} {D : ZMod p → Prop} {u : ZMod p → V}
    (h : GraphCover k D u P) (f : ZMod p →+ ZMod Q) (g : V →+ ZMod Q) (c : ZMod Q) :
    let A := (univ.filter D).image fun x => (f x,g (u x)+c)
    Covered k (p*2^k) (A+A) (fun i => g (P i)) ∧
      Covered k (p*2^k) (A-A) (fun i => g (P i)) := by
  intro A
  constructor
  · apply h.1.map f g (c+c)
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    refine ⟨_,add_mem_add (mem_image_of_mem _ hx') (mem_image_of_mem _ hy'),?_⟩
    simp [add_add_add_comm]
  · apply h.2.map f g 0
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    obtain ⟨y,hy',rfl⟩ := mem_image.mp hy
    refine ⟨_,sub_mem_sub (mem_image_of_mem _ hx') (mem_image_of_mem _ hy'),?_⟩
    simp

omit [NeZero Q] in
lemma integer_plane {P : Fin d → ℤ} {D : ZMod p → Prop} {u : ZMod p → ℤ}
    (h : GraphCover k D u P) :
    ∃ (Q : ℕ) (_ : NeZero Q) (e : p ∣ Q) (f : ZMod p → Plane Q)
      (c : ℤ) (V : Fin d → ZMod Q),
      (∀ x, ZMod.castHom e (ZMod p) (f x).1 = x) ∧
      (∀ x, ((f x).2.val:ℤ) = u x - c) ∧
      (let A := (univ.filter D).image f
       Covered k (p*2^k) (A+A) V ∧ Covered k (p*2^k) (A-A) V) := by
  obtain ⟨x₀,_,hx⟩ := exists_min_image univ u univ_nonempty
  let N := univ.sup (fun x => (u x-u x₀).toNat)
  let M := 1+p*N
  have hp := NeZero.pos p
  have hm : 0 < M := by unfold M;omega
  let : NeZero (p*M) := ⟨(Nat.mul_pos hp hm).ne'⟩
  let f : ZMod p →+ ZMod (p*M) := AddMonoidHom.mk' _ (GraphLift.entry_add M)
  let g := (Int.castRingHom (ZMod (p*M))).toAddMonoidHom
  refine ⟨p*M,inferInstance,dvd_mul_right p M,fun x => (f x,g (u x)+g (-u x₀)),
    u x₀,_,fun x => ?_,fun x => ?_,h.map f g (g (-u x₀))⟩
  · change ZMod.castHom (dvd_mul_right p M) (ZMod p) (GraphLift.entry M x) = x
    rw [GraphLift.entry,map_mul,map_natCast,map_natCast,ZMod.natCast_zmod_val]
    simp [M]
  · have hh : u x₀ ≤ u x := hx x (mem_univ _)
    have h₁ : (u x-u x₀).toNat ≤ N := le_sup (f:=fun x => (u x-u x₀).toNat) (mem_univ x)
    have h₂ : N ≤ p*N := Nat.le_mul_of_pos_left _ hp
    have h₃ : M ≤ p*M := Nat.le_mul_of_pos_left _ hp
    have hl : (u x-u x₀).toNat < p*M :=
      h₁.trans_lt ((h₂.trans_lt (by unfold M;omega : p*N < M)).trans_le h₃)
    have he : ((u x-u x₀).toNat:ℤ) = u x-u x₀ := Int.toNat_of_nonneg (sub_nonneg.mpr hh)
    change (((g (u x)+g (-u x₀)).val):ℤ) = _
    rw [←map_add,←sub_eq_add_neg,← he]
    change ((((((u x-u x₀).toNat:ℤ):ZMod (p*M))).val):ℤ) = _
    rw [Int.cast_natCast,ZMod.val_natCast_of_lt hl]

omit [NeZero Q] in
lemma adapt {D : ZMod p → Prop} {P : Fin d → ZMod Q}
    {f : ZMod p → Plane Q} (hf : Function.Injective f) (hd : eps k ≤ pr D)
    (hc : let A := (univ.filter D).image f
          Covered k (p*2^k) (A+A) P ∧ Covered k (p*2^k) (A-A) P) :
    let A := (univ.filter D).image f
    A.Nonempty ∧ Cover (k+k) A P ∧ (p:ℝ)/2^(k+k) ≤ len A := by
  let A := (univ.filter D).image f
  have hm : (p:ℝ)/2^k ≤ len A := by
    have hh := GraphLift.len_pr (S:=univ.filter D) |>.mp (hd.trans
      (Cube.pr_mono fun x hx => mem_filter.mpr ⟨mem_univ x,hx⟩))
    simpa only [A,len,card_image_of_injective _ hf] using hh
  have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have h₁ : p ≤ A.card*2^k := by
    rw [div_le_iff₀ (by positivity)] at hm
    unfold len at hm
    exact_mod_cast hm
  have h₂ : p*2^k ≤ 2^(k+k)*A.card :=
    (Nat.mul_le_mul_right _ h₁).trans_eq (by rw [pow_add];ring)
  exact ⟨card_pos.mp (Nat.cast_pos.mp ((div_pos hpos (by positivity)).trans_le hm)),
    ⟨hc.1.mono (by omega) h₂,hc.2.mono (by omega) h₂⟩,
    (div_le_div_of_nonneg_left hpos.le (by positivity) (pow_le_pow_right₀
      (by norm_num) (Nat.le_add_right k k))).trans hm⟩

end Cyclic.Orders.NearFour.Exact
end
