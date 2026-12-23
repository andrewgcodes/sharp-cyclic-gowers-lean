import U3PartnersDefs

noncomputable section
open Finset
open scoped Classical Pointwise BigOperators ComplexConjugate
namespace Cyclic.U3.Predict
open Cube (len)
open Cyclic.Gowers (chi spectrum autocorrR hat)
set_option autoImplicit false
variable {n a b c d k p : ℕ} {D E S T : Finset (ZMod p)}
  {V : Type} [AddCommGroup V] [DecidableEq V] {f : ZMod p → V}
  {γ : Fin d → ZMod p} {r : ℝ}

open Cube (len_pos len_nonneg)

omit [AddCommGroup V] in
lemma graph_len (D : Finset (ZMod p)) (f : ZMod p → V) : len (graph D f) = len D := by
  rw [graph,len,card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
  rfl

omit [AddCommGroup V] in
lemma graph_mem {x : ZMod p} (hx : x ∈ D) : (x,f x) ∈ graph D f := mem_image_of_mem _ hx

omit [AddCommGroup V] in
lemma graph_points (D : Finset (ZMod p)) (f : ZMod p → V) :
    graph D f = Cube.points f D := by
  exact congrArg (fun i => @Finset.image _ _ i (fun x => (x,f x)) D) (Subsingleton.elim _ _)

lemma triple_mem {G : Type} [AddCommGroup G] [DecidableEq G] {S : Finset G}
    {x y z : G} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) : x+y+z ∈ (3:ℕ) • S := by
  rw [show 3 = (1:ℕ)+1+1 by rfl,add_smul,add_smul,one_smul]
  exact add_mem_add (add_mem_add hx hy) hz

lemma plun {G : Type} [AddCommGroup G] [DecidableEq G] {S : Finset G}
    (hs : S.Nonempty) {K : ℝ} (hk : len (S+S) ≤ K*len S) (a b : ℕ) :
    len (a • S - b • S) ≤ K^(a+b)*len S := by
  have h : len (a • S - b • S) ≤ (len (S+S)/len S)^(a+b)*len S := by
    have h' := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_add hs S a b
    have h0 := card_pos.mpr hs
    unfold len
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h' ⊢
    exact_mod_cast h'
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (div_nonneg (len_nonneg _) (len_nonneg _)) ((div_le_iff₀ (len_pos hs)).mpr hk) _)
    (len_nonneg _))

omit [AddCommGroup V] in
lemma max_fibre (hD : D.Nonempty) (f : ZMod p → V) :
    ∃ E ⊆ D, E.Nonempty ∧ (∃ v, ∀ x ∈ E, f x = v) ∧
      len D ≤ len E * len (D.image f) := by
  let fib := fun v => D.filter (fun x => f x = v)
  obtain ⟨v,hv,h⟩ := exists_max_image (D.image f) (fun v => (fib v).card) (hD.image f)
  have hcard := card_le_mul_card_image_of_maps_to
    (show ∀ x ∈ D, f x ∈ D.image f from fun _ hx => mem_image_of_mem _ hx) (fib v).card h
  obtain ⟨x,hx,he⟩ := mem_image.mp hv
  refine ⟨fib v,filter_subset _ _,⟨x,mem_filter.mpr ⟨hx,he⟩⟩,
    ⟨v,fun _ hy => (mem_filter.mp hy).2⟩,?_⟩
  unfold len
  exact_mod_cast hcard

lemma disjoint_fibre (hED : E ⊆ D) {v : V} (he : ∀ x ∈ E, f x = v) :
    len (E+E) * len (D.image f) ≤ len ((3:ℕ) • graph D f) := by
  have hrep (y : V) (hy : y ∈ D.image f) := mem_image.mp hy
  choose! r hr h using hrep
  let φ := fun z : ZMod p × V => (z.1 + r z.2, v+v+z.2)
  rw [← Cube.len_prod]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn φ
  · rintro ⟨x,y⟩ hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    have ht := triple_mem (graph_mem (f := f) (hED ha)) (graph_mem (hED hb)) (graph_mem (hr y hy))
    rw [he a ha,he b hb,h y hy] at ht
    exact ht
  · rintro ⟨w,y⟩ _ ⟨w',y'⟩ _ heq
    obtain ⟨hw,hy⟩ := Prod.mk.inj heq
    obtain rfl := add_left_cancel hy
    exact Prod.ext (add_right_cancel hw) rfl

def useful (D : Finset (ZMod p)) (f : ZMod p → V) : Finset V :=
  let B := (2:ℕ) • graph D f
  ((B-B).filter (fun z => z.1 = 0)).image Prod.snd

lemma useful_mem {u : V} :
    u ∈ useful D f ↔ (0,u) ∈ (2:ℕ) • graph D f - (2:ℕ) • graph D f := by
  constructor
  · intro h
    obtain ⟨⟨x,y⟩,hh,rfl⟩ := mem_image.mp h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hh
    change x = 0 at h₂
    subst x
    exact h₁
  · exact fun h => mem_image.mpr ⟨(0,u),mem_filter.mpr ⟨h,rfl⟩,rfl⟩

lemma shift_useful (hED : E ⊆ D) {v : V} (he : ∀ x ∈ E, f x = v)
    {x y : ZMod p} (hx : x ∈ D) (hy : y ∈ D) (h : x-y ∈ E-E) :
    f x-f y ∈ useful D f := by
  obtain ⟨a,ha,b,hb,h⟩ := mem_sub.mp h
  rw [useful_mem,two_smul]
  refine mem_sub.mpr ⟨_,add_mem_add (graph_mem hx) (graph_mem (hED hb)),
    _,add_mem_add (graph_mem hy) (graph_mem (hED ha)),?_⟩
  apply Prod.ext
  · simp only [Prod.fst_add,Prod.fst_sub]
    rw [show x+b-(y+a) = x-y-(a-b) by abel, h,sub_self]
  · simp only [Prod.snd_add,Prod.snd_sub,he _ ha,he _ hb,add_sub_add_right_eq_sub]

lemma useful_count (D : Finset (ZMod p)) (f : ZMod p → V) :
    len D * len (useful D f) ≤ len ((3:ℕ) • graph D f - (2:ℕ) • graph D f) := by
  rw [← Cube.len_prod]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z : ZMod p × V => (z.1,f z.1+z.2))
  · rintro ⟨x,v⟩ hz
    obtain ⟨hx,hv⟩ := mem_product.mp hz
    obtain ⟨u,hu,w,hw,he⟩ := mem_sub.mp (useful_mem.mp hv)
    rw [show (3:ℕ)=1+2 by rfl,add_smul,one_smul]
    refine mem_sub.mpr ⟨_,add_mem_add (graph_mem hx) hu,_,hw,?_⟩
    rw [add_sub_assoc,he]
    simp
  · rintro ⟨x,v⟩ _ ⟨y,w⟩ _ he
    obtain ⟨rfl,h⟩ := Prod.mk.inj he
    exact Prod.ext rfl (add_left_cancel h)

#print axioms disjoint_fibre
#print axioms shift_useful
#print axioms useful_count


variable [NeZero p]

def mass (D : Finset (ZMod p)) := len D / p

lemma mass_pos (he : E.Nonempty) : 0 < mass E :=
  div_pos (len_pos he) (Nat.cast_pos.mpr (NeZero.pos _))

omit [NeZero p] in
lemma useful_shifts (hD : D.Nonempty) {K : ℝ}
    (h : len (graph D f+graph D f) ≤ K*len D) :
    ∃ E : Finset (ZMod p), E.Nonempty ∧ len D ≤ len E * len (D.image f) ∧
      len (E+E) ≤ K^3*len E ∧ len (useful D f) ≤ K^5 ∧
      ∀ x ∈ D, ∀ y ∈ D, x-y ∈ E-E → f x-f y ∈ useful D f := by
  obtain ⟨E,hED,hE,⟨v,he⟩,hsize⟩ := max_fibre hD f
  have h' : len (graph D f+graph D f) ≤ K*len (graph D f) := by rw [graph_len]; exact h
  have hg : (graph D f).Nonempty := hD.image _
  have hk : 0 ≤ K := nonneg_of_mul_nonneg_left ((len_nonneg _).trans h) (len_pos hD)
  refine ⟨E,hE,hsize,?_,?_,fun _ hx _ hy => shift_useful hED he hx hy⟩
  · have h₃ := plun hg h' 3 0
    rw [Nat.add_zero,zero_smul,sub_zero,graph_len] at h₃
    apply le_of_mul_le_mul_right _ (len_pos (hD.image f))
    rw [mul_assoc (K^3)]
    exact (disjoint_fibre hED he).trans
      (h₃.trans (mul_le_mul_of_nonneg_left hsize (by positivity)))
  · have h₅ := plun hg h' 3 2
    rw [graph_len,mul_comm] at h₅
    exact le_of_mul_le_mul_left ((useful_count _ _).trans h₅) (len_pos hD)

omit [AddCommGroup V] in
lemma fibre_density
    (hd : (p:ℝ)/2^(a*n) ≤ len D) (hf : len (D.image f) ≤ 2^(a*n^2))
    (he : len D ≤ len E * len (D.image f)) :
    1 ≤ mass E * 2^((2*a)*n^2) := by
  have hp := Nat.cast_pos (α := ℝ) |>.mpr (NeZero.pos p)
  have hs := ((div_le_iff₀ (by positivity : (0:ℝ)<2^(a*n))).mp hd).trans
    (mul_le_mul_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_left hf (len_nonneg _)))
      (by positivity))
  rw [mul_assoc,← pow_add] at hs
  rw [mass,div_mul_eq_mul_div,le_div_iff₀ hp,one_mul]
  apply hs.trans
  apply mul_le_mul_of_nonneg_left _ (len_nonneg _)
  apply pow_le_pow_right₀ (by norm_num)
  have hnm := Nat.mul_le_mul_left a (Nat.le_self_pow (by decide : 2 ≠ 0) n)
  rw [mul_assoc,two_mul]
  omega

#print axioms useful_shifts
#print axioms fibre_density

end Cyclic.U3.Predict
end
