import CubicTools
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa
import Mathlib.Combinatorics.Additive.RuzsaCovering

/-! ## WordSets -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

def len {α : Type} (S : Finset α) : ℝ := S.card

theorem len_nonneg {α : Type} (S : Finset α) : 0 ≤ len S := Nat.cast_nonneg _

theorem len_pos {α : Type} {S : Finset α} (h : S.Nonempty) : 0 < len S :=
  Nat.cast_pos.mpr (card_pos.mpr h)

theorem len_card {α : Type} [Fintype α] (S : Finset α) : len S ≤ size α :=
  Nat.cast_le.mpr (card_le_univ S)

theorem len_mono {α : Type} {S T : Finset α} (h : S ⊆ T) : len S ≤ len T :=
  Nat.cast_le.mpr (card_le_card h)

theorem len_image {α β : Type} [DecidableEq β] (S : Finset α) (f : α → β) :
    len (S.image f) ≤ len S := Nat.cast_le.mpr card_image_le

theorem len_prod {α β : Type} (S : Finset α) (T : Finset β) :
    len (S ×ˢ T) = len S * len T := by simp [len,card_product]

theorem len_union {α : Type} [DecidableEq α] (S T : Finset α) : len (S ∪ T) ≤ len S + len T := by
  unfold len
  exact_mod_cast card_union_le S T

theorem len_insert {α : Type} [DecidableEq α] (a : α) (S : Finset α) : len (insert a S) ≤ len S + 1 := by
  unfold len
  exact_mod_cast card_insert_le a S

theorem len_add [DecidableEq V] (S T : Finset V) : len (S+T) ≤ len S * len T := by
  unfold len
  exact_mod_cast card_add_le

theorem len_sub [DecidableEq V] (S T : Finset V) : len (S-T) ≤ len S * len T := by
  unfold len
  exact_mod_cast card_sub_le

theorem len_sum [DecidableEq V] (S : Finset V) (n : ℕ) : len (n • S) ≤ len S ^ n := by
  induction n with
  | zero => simp [len]
  | succ n ih =>
    rw [succ_nsmul,pow_succ]
    exact (len_add _ _).trans (mul_le_mul_of_nonneg_right ih (len_nonneg _))

theorem len_biUnion {α β : Type} [DecidableEq β] (S : Finset α) (T : α → Finset β) {c : ℝ}
    (hc : ∀ i ∈ S, len (T i) ≤ c) : len (S.biUnion T) ≤ len S * c := by
  calc
    _ ≤ ∑ i ∈ S, len (T i) := by
      unfold len
      exact_mod_cast card_biUnion_le
    _ ≤ ∑ _ ∈ S, c := sum_le_sum hc
    _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl

theorem plunnecke [DecidableEq V] (S : Finset V) (hs : S.Nonempty) (r t : ℕ) :
    len (r • S - t • S) ≤ (len (S-S)/len S)^(r+t) * len S := by
  have h := pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hs S r t
  have hn := Finset.card_pos.mpr hs
  unfold len
  rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at h ⊢
  exact_mod_cast h

theorem len_bound {α : Type} [DecidableEq α] {n : ℕ} (v : Fin n → α) :
    len (univ.image v) ≤ n := by
  simpa [len] using len_image univ v

omit [Fintype H] in
def points (u : H → V) (S : Finset H) := S.image fun x => (x,u x)

omit [Fintype H] [AddCommGroup V] [AddCommGroup H] in
theorem len_points (u : H → V) (S : Finset H) :
    len (points u S) = len S := by
  unfold len points
  rw [card_image_of_injective]
  exact fun _ _ e => congrArg Prod.fst e

def defect (u : H → V) (x y : H) := u x + u y - u (x+y)
def defects (u : H → V) := univ.image fun z : H × H => defect u z.1 z.2
def values (u : H → V) := univ.image u

theorem defect_mem (u : H → V) (x y : H) : defect u x y ∈ defects u :=
  mem_image_of_mem (fun z : H × H => defect u z.1 z.2) (mem_univ (x,y))

omit [AddCommGroup H] [AddCommGroup V] in
theorem value_mem (u : H → V) (x : H) : u x ∈ values u := mem_image_of_mem _ (mem_univ x)

end Cube
end Cyclic

end

/-! ## Extract -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

def rep (A : H → Prop) (f : H → V) (x y : H) (z : H × H) :=
  A x ∧ x-y = z.1-z.2 ∧ f x-f y = f z.1-f z.2

def energy (A : H → Prop) (f : H → V) :=
  num (fun z : (H × H) × H × H => rep A f z.1.1 z.1.2 z.2)

variable (A : H → Prop) (f : H → V)

omit [Fintype H] in
theorem rep_determ : deterministic (rep A f) := by
  constructor
  · exact fun _ _ _ _ h e => sub_right_inj.mp (h.2.1.trans e.2.1.symm)
  · exact fun _ _ _ _ h e => sub_left_inj.mp (h.2.1.trans e.2.1.symm)

theorem rep_bound (x y : H) : num (rep A f x y) ≤ size H := by
  apply num_range _ Prod.fst
  intro a b ha hb h
  have hx := ha.2.1.symm.trans hb.2.1
  rw [h] at hx
  exact Prod.ext h (sub_right_inj.mp hx)

def lift (x : H) := (x,f x)

omit [Fintype H] in
theorem rep_eq {a b : H} {s : H × H} (h : rep A f a b s) :
    lift f a - lift f b = lift f s.1 - lift f s.2 := Prod.ext h.2.1 h.2.2

def fourMap (s : Four (H × H)) :=
  (lift f s.1.1.1 - lift f s.1.1.2) - (lift f s.1.2.1 - lift f s.1.2.2) +
  ((lift f s.2.1.1 - lift f s.2.1.2) - (lift f s.2.2.1 - lift f s.2.2.2))

omit [Fintype H] in
theorem is_available {a b : H} {s : Four (H × H)} (h : available (rep A f) a b s) :
    A a ∧ fourMap f s = lift f a - lift f b := by
  obtain ⟨z,⟨h₁,h₂⟩,h₃,h₄⟩ := h
  refine ⟨h₁.1,?_⟩
  rw [fourMap,← rep_eq _ _ h₁,← rep_eq _ _ h₂,← rep_eq _ _ h₃,← rep_eq _ _ h₄]
  abel

theorem many_fibres {Y : Type} [Fintype Y] {W : Type}
    (D : Finset W) (g : Y → W) (a : ℝ)
    (h : ∀ w ∈ D, a ≤ num (fun y => g y=w)) :
    len D*a ≤ size Y := by
  have hh := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at hh
  apply hh.trans
  simp only [num_sum]
  rw [sum_comm]
  apply le_trans (b:=∑ _ : Y, (1:ℝ))
  · apply sum_le_sum
    intro y _
    rw [sum_ite_eq]
    split <;> norm_num
  · simp [size]

theorem graph_piece (K : ℝ) (hk : 0 < K) (h : size H^3/K ≤ energy A f) :
    ∃ S : Finset H, (∀ x ∈ S, A x) ∧ size H ≤ (8*K)*len S ∧
    len (points f S - points f S) ≤ 8388608*K^9*size H := by
  obtain ⟨P,hP,hp⟩ := walk_codes (rep A f) (1/K) (by positivity) (rep_determ A f)
    (rep_bound A f) (by rw [one_div,inv_mul_eq_div]; exact h)
  let S := univ.filter P
  let t := (1/K)^9*size H^7/8388608
  have hn := size_pos H
  have ht : 0 < t := by unfold t; positivity
  refine ⟨S,?_,?_,?_⟩
  · intro x hx
    have he : 0 < num (available (rep A f) x x) :=
      ht.trans_le (hp _ _ (mem_filter.mp hx).2 (mem_filter.mp hx).2)
    unfold num at he
    obtain ⟨z,hz⟩ := card_pos.mp
      (show 0 < (univ.filter (available (rep A f) x x)).card by exact_mod_cast he)
    exact (is_available A f (mem_filter.mp hz).2).1
  · change _ ≤ 8*K*num P
    field_simp at hP
    linarith only [hP]
  · have hh (w) (hw : w ∈ points f S - points f S) :
        t ≤ num (fun y => fourMap f y=w) := by
      obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hw
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hv
      exact (hp a b (mem_filter.mp ha).2 (mem_filter.mp hb).2).trans
        (num_mono (fun _ hq => (is_available A f hq).2))
    have hm := many_fibres _ _ _ hh
    rw [show size (Four (H × H))=size H^8 by unfold Four; simp only [size_prod]; ring] at hm
    apply le_of_mul_le_mul_right _ ht
    apply hm.trans_eq
    unfold t
    field_simp

end Cube
end Cyclic

end

/-! ## Extend -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

variable (f : H → V) (S : Finset H)

theorem representatives (hs : S.Nonempty) (D : ℝ) (hd : size H ≤ D*len S) :
    ∃ (U : H → V) (c : V) (T : Finset H), U 0=0 ∧ c ∈ values f ∧
      (∀ x ∈ S, f x = U x + c) ∧ len T ≤ D+2 ∧
      ∀ x, ∃ t ∈ T, (x-t,U x) ∈ points f S - points f S := by
  have hx : (↑(univ+S).card:ℝ) ≤ D*(S.card:ℝ) := (len_card _).trans hd
  obtain ⟨F,_,hF,hcov⟩ := ruzsa_covering_add hs hx
  have he : ∃ a ∈ S, (0:H) ∈ S → a=0 := by
    by_cases h : (0:H) ∈ S
    · exact ⟨0,h,fun _ => rfl⟩
    · obtain ⟨a,ha⟩ := hs
      exact ⟨a,ha,fun he => (h he).elim⟩
  obtain ⟨a,ha,h0⟩ := he
  let T := insert 0 (insert a F)
  have hg (x : H) : ∃ v : V, (x=0 → v=0) ∧ (x∈S → f x=v+f a) ∧
      ∃ t∈T, (x-t,v) ∈ points f S - points f S := by
    by_cases he : x ∈ S
    · refine ⟨f x-f a,?_,fun _ => (sub_add_cancel _ _).symm,a,
        mem_insert_of_mem (mem_insert_self _ _),?_⟩
      · intro h
        subst x
        rw [h0 he,sub_self]
      · exact sub_mem_sub (mem_image_of_mem (fun i => (i,f i)) he)
          (mem_image_of_mem (fun i => (i,f i)) ha)
    · by_cases h : x=0
      · subst x
        refine ⟨0,fun _ => rfl,fun hx => (he hx).elim,0,mem_insert_self _ _,?_⟩
        have h₁ := mem_image_of_mem (fun i => (i,f i)) ha
        simpa only [points,sub_self,Prod.mk_zero_zero] using sub_mem_sub h₁ h₁
      · obtain ⟨t,ht,z,hz,heq⟩ := mem_add.mp (hcov (mem_univ x))
        obtain ⟨u,hu,w,hw,rfl⟩ := mem_sub.mp hz
        refine ⟨f u-f w,fun hx => (h hx).elim,fun hx => (he hx).elim,t,
          mem_insert_of_mem (mem_insert_of_mem ht),?_⟩
        rw [← heq,add_sub_cancel_left]
        exact sub_mem_sub (mem_image_of_mem (fun i => (i,f i)) hu)
          (mem_image_of_mem (fun i => (i,f i)) hw)
  choose U hU using hg
  refine ⟨U,f a,T,(hU 0).1 rfl,value_mem _ _,fun x hx => (hU _).2.1 hx,?_,
    fun x => (hU _).2.2⟩
  have ht := len_insert 0 (insert a F)
  have ht' := len_insert a F
  change len F ≤ D at hF
  unfold T
  linarith only [ht,ht',hF]

def translate (G : Type) [AddCommGroup G] (t : H) := (t,(0:G))

theorem extended_range (U : H → V) (T : Finset H)
    (h : ∀ x, ∃ t ∈ T, (x-t,U x) ∈ points f S - points f S) :
    values U ⊆ values f - values f := by
  intro y hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp hy
  obtain ⟨t,_,ht⟩ := h x
  obtain ⟨u,hu,v,hv,he⟩ := mem_sub.mp ht
  obtain ⟨a,_,rfl⟩ := mem_image.mp hu
  obtain ⟨b,_,rfl⟩ := mem_image.mp hv
  exact mem_sub.mpr ⟨f a,value_mem f _,f b,value_mem f _,congrArg Prod.snd he⟩

omit [Fintype H] in
theorem join_four {z₁ z₂ z₃ z₀ : H × V} {Z : Finset (H × V)}
    (h₀ : z₀ ∈ Z) (h₁ : z₁ ∈ Z-Z) (h₂ : z₂ ∈ Z-Z) (h₃ : z₃ ∈ Z-Z) :
    z₁+z₂-z₃+z₀ ∈ (4:ℕ) • Z - (3:ℕ) • Z := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp h₁
  obtain ⟨c,hc,d,hd,rfl⟩ := mem_sub.mp h₂
  obtain ⟨e,he,f,hf,rfl⟩ := mem_sub.mp h₃
  have h3 (x y z : H × V) (hx : x ∈ Z) (hy : y ∈ Z) (hz : z ∈ Z) :
      x+y+z ∈ (3:ℕ) • Z := by
    rw [show (3:ℕ)=1+1+1 by decide,add_smul,add_smul,one_smul]
    exact add_mem_add (add_mem_add hx hy) hz
  have h4 : a+c+f+z₀ ∈ (4:ℕ) • Z := by
    rw [show (4:ℕ)=3+1 by decide,add_smul,one_smul]
    exact add_mem_add (h3 _ _ _ ha hc hf) h₀
  rw [show a-b+(c-d)-(e-f)+z₀=a+c+f+z₀-(b+d+e) by abel]
  exact sub_mem_sub h4 (h3 _ _ _ hb hd he)

theorem extension_bound (U : H → V) (T : Finset H)
    (h : ∀ x, ∃ t ∈ T, (x-t,U x) ∈ points f S - points f S)
    (hs : S.Nonempty) :
    len (defects U) ≤ len T ^ 3 * (len (points f S - points f S)/len S)^7 := by
  let Z := points f S
  let Z₀ := T.image (translate V)
  let Z₁ := Z₀+Z₀-Z₀
  let W := (4:ℕ) • Z - (3:ℕ) • Z
  let m := fun i : V × (H × V) => ((0:H),i.1) + i.2
  have h1 : Set.MapsTo m (↑(defects U ×ˢ Z)) (↑(Z₁+W)) := by
    rintro ⟨v,z⟩ hz
    obtain ⟨hv,hz'⟩ := mem_product.mp hz
    obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hv
    obtain ⟨t,ht,hu⟩ := h a
    obtain ⟨s,hs',hv⟩ := h b
    obtain ⟨r,hr,hw⟩ := h (a+b)
    have he : translate V t + translate V s - translate V r ∈ Z₁ :=
      sub_mem_sub (add_mem_add (mem_image_of_mem _ ht) (mem_image_of_mem _ hs'))
        (mem_image_of_mem _ hr)
    refine mem_add.mpr ⟨_,he,_,join_four hz' hu hv hw,?_⟩
    apply Prod.ext
    · simp only [translate,m,Prod.fst_add,Prod.fst_sub]
      abel
    · simp only [translate,m,defect,Prod.snd_add,Prod.snd_sub,zero_add,sub_zero]
  have h2 : Set.InjOn m (↑(defects U ×ˢ Z)) := by
    rintro ⟨a,x⟩ hx ⟨b,y⟩ hy e
    obtain ⟨u,_,rfl⟩ := mem_image.mp (mem_product.mp hx).2
    obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_product.mp hy).2
    have he := congrArg Prod.fst e
    simp only [m,Prod.fst_add,zero_add] at he
    subst v
    exact Prod.ext (congrArg Prod.snd (add_right_cancel e)) rfl
  have h3 : len (defects U)*len Z ≤ len (Z₁+W) := by
    rw [← len_prod]
    exact Nat.cast_le.mpr (card_le_card_of_injOn m h1 h2)
  have h4 : len Z₁ ≤ len T ^3 := by
    have hi : len Z₀ ≤ len T := len_image T (translate V)
    apply (len_sub (Z₀+Z₀) Z₀).trans
    apply le_trans (mul_le_mul_of_nonneg_right (len_add Z₀ Z₀) (len_nonneg Z₀))
    rw [← pow_two,← pow_succ]
    exact pow_le_pow_left₀ (len_nonneg _) hi _
  have hn : 0 < len Z := by rw [show len Z = len S from len_points f S]; exact len_pos hs
  have h5 : len W ≤ (len (Z-Z)/len Z)^7*len Z := plunnecke Z (hs.image (lift f)) 4 3
  rw [← len_points f S]
  apply le_of_mul_le_mul_right _ hn
  rw [mul_assoc]
  exact (h3.trans (len_add Z₁ W)).trans (mul_le_mul h4 h5 (len_nonneg W) (pow_nonneg (len_nonneg T) 3))

end Cube
end Cyclic

end

/-! ## GraphModel -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

def limitD (K : ℝ) := (8*K+2)^3 * (8388608*K^9*(8*K))^7

def admissible (f : H → V) (K : ℝ) (g : (H → V) × V) :=
  g.1 0 = 0 ∧ len (defects g.1) ≤ limitD K ∧
  values g.1 ⊆ values f - values f ∧ g.2 ∈ values f

theorem graph_model (A : H → Prop) (f : H → V) (K : ℝ) (hk : 0 < K)
    (he : size H^3/K ≤ energy A f) :
    ∃ g, admissible f K g ∧
      size H/(8*K) ≤ num (fun x => A x ∧ f x = g.1 x + g.2) := by
  obtain ⟨S,hS,hd,hc⟩ := graph_piece A f K hk he
  have h0 : size H/(8*K) ≤ len S := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact hd
  have h1 : 0 < len S := (div_pos (size_pos H) (by positivity)).trans_le h0
  have hs : S.Nonempty := card_pos.mp (Nat.cast_pos.mp h1)
  obtain ⟨U,c,T,hu,hc',hS',hT,ht⟩ := representatives f S hs _ hd
  have h2 : len (points f S - points f S) / len S ≤ 8388608*K^9*(8*K) := by
    rw [div_le_iff₀ h1,mul_assoc]
    exact hc.trans (mul_le_mul_of_nonneg_left hd (by positivity))
  have h3 := extension_bound f S U T ht hs
  have h4 : len (defects U) ≤ limitD K := by
    unfold limitD
    exact h3.trans (mul_le_mul (pow_le_pow_left₀ (len_nonneg _) hT _)
      (pow_le_pow_left₀ (div_nonneg (len_nonneg _) h1.le) h2 _)
      (pow_nonneg (div_nonneg (len_nonneg _) h1.le) _) (by positivity))
  refine ⟨(U,c),⟨hu,h4,extended_range f S U T ht,hc'⟩,?_⟩
  apply h0.trans
  rw [show len S = num (fun x => x ∈ S) by simp [num,len]]
  exact num_mono fun x hx => ⟨hS x hx,hS' x hx⟩

theorem energy_count (A : H → Prop) (f : H → V) :
    energy A f = ∑ x, if A x then
       num (fun z : H × H × H => x-z.1 = z.2.1-z.2.2 ∧
         f x-f z.1 = f z.2.1-f z.2.2) else 0 := by
  let r := fun x (z : H × H × H) => x-z.1 = z.2.1-z.2.2 ∧
         f x-f z.1 = f z.2.1-f z.2.2
  change _ = ∑ x, if A x then num (r x) else 0
  rw [← num_rect A r]
  simp only [energy,rep,num_sum,Fintype.sum_prod_type,r]

def squares (f : H → V) (x : H) := num (fun z : H × H =>
  f x - f (x+z.1) = f (x+z.2) - f (x+z.1+z.2))

theorem energy_lower (A : H → Prop) (f : H → V) (b : ℝ)
    (h : ∀ x, A x → b ≤ squares f x) : num A * b ≤ energy A f := by
  rw [energy_count,num_mul]
  apply sum_le_sum
  intro x _
  by_cases he : A x
  · rw [if_pos he,if_pos he]
    apply (h x he).trans
    apply num_inj (fun a => (x+a.1,x+a.2,x+a.1+a.2))
    · intro a ha
      exact ⟨by dsimp; abel,ha⟩
    · intro a z _ _ h
      exact Prod.ext (add_left_cancel (congrArg Prod.fst h))
        (add_left_cancel (congrArg (fun i => i.2.1) h))
  · rw [if_neg he,if_neg he]

end Cube
end Cyclic

end

/-! ## Seeds -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

theorem num_complement (P : ω → Prop) :
    num (fun x => ¬ P x) = size ω - num P := by
  have h := num_split (fun _ : ω => True) P
  rw [show num (fun _ : ω => True)=size ω by simp [num,size]] at h
  simp only [true_and] at h
  linarith only [h]

theorem num_univ (ω : Type) [Fintype ω] : num (fun _ : ω => True) = size ω := by simp [num,size]

omit [Fintype α] in
theorem partial_cover (P : ω → Prop) (R : ω → α → Prop) (ok : α → Prop) (ε D : ℝ)
    (step : ∀ U : ω → Prop, (∀ x, U x → P x) → ε < num U →
      ∃ y, ok y ∧ D ≤ num (fun x => U x ∧ R x y)) (n : ℕ) :
    ∃ Y : Finset α, len Y ≤ n ∧ (∀ y ∈ Y, ok y) ∧
      (num (fun x => P x ∧ ∀ y ∈ Y, ¬R x y) ≤ ε ∨
      num (fun x => P x ∧ ∀ y ∈ Y, ¬R x y) ≤ size ω - n*D) := by
  induction n with
  | zero =>
    refine ⟨∅,by simp [len],by simp,Or.inr ?_⟩
    rw [Nat.cast_zero,zero_mul,sub_zero]
    exact num_le _
  | succ n ih =>
    obtain ⟨Y,hy,ho,hc⟩ := ih
    let U := fun x => P x ∧ ∀ y ∈ Y, ¬R x y
    by_cases h₀ : num U ≤ ε
    · exact ⟨Y,hy.trans (Nat.cast_le.mpr (Nat.le_succ _)),ho,Or.inl h₀⟩
    obtain ⟨y,hy₀,hs⟩ := step U (fun _ h => h.1) (lt_of_not_ge h₀)
    refine ⟨insert y Y,?_,?_,Or.inr ?_⟩
    · rw [Nat.cast_succ]
      exact (len_insert y Y).trans (add_le_add hy le_rfl)
    · intro z hz
      rcases mem_insert.mp hz with rfl|hz'
      · exact hy₀
      · exact ho z hz'
    · apply le_trans (b := num (fun x => U x ∧ ¬R x y))
      · apply num_mono
        intro x hx
        exact ⟨⟨hx.1,fun a ha => hx.2 _ (mem_insert_of_mem ha)⟩,hx.2 _ (mem_insert_self _ _)⟩
      · have h1 : num U ≤ size ω - n*D := hc.resolve_left h₀
        have h2 := num_split U (fun x => R x y)
        rw [Nat.cast_succ,add_mul,one_mul]
        linarith only [hs,h1,h2]

omit [Fintype α] in
theorem greedy_cover (P : ω → Prop) (R : ω → α → Prop) (ok : α → Prop) (ε K : ℝ)
    (hε : 0 ≤ ε) (hk : 0 < K)
    (step : ∀ U : ω → Prop, (∀ x, U x → P x) → ε < num U →
      ∃ y, ok y ∧ size ω/K ≤ num (fun x => U x ∧ R x y)) :
    ∃ Y : Finset α, len Y ≤ K+1 ∧ (∀ y ∈ Y, ok y) ∧
      num (fun x => P x ∧ ∀ y ∈ Y, ¬R x y) ≤ ε := by
  obtain ⟨Y,h₁,h₂,h₃⟩ := partial_cover P R ok _ _ step ⌈K⌉₊
  have hm : size ω ≤ (⌈K⌉₊:ℝ)*(size ω/K) := by
    rw [← mul_div_assoc,le_div_iff₀ hk,mul_comm (size ω)]
    exact mul_le_mul_of_nonneg_right (Nat.le_ceil K) (size_nonneg ω)
  exact ⟨Y,h₁.trans (Nat.ceil_lt_add_one hk.le).le,h₂,
    h₃.elim id (fun h => h.trans ((sub_nonpos.mpr hm).trans hε))⟩

theorem seeds [Nonempty α] (P : ω → Prop) (R : ω → α → Prop) (ε d : ℝ)
    (hε : 0 < ε) (hd : 0 < d)
    (h : ∀ x, P x → size α/d ≤ num (R x)) :
    ∃ Y : Finset α, len Y ≤ d/ε+1 ∧
      num (fun x => P x ∧ ∀ y ∈ Y, ¬R x y) ≤ ε * size ω := by
  have h₀ (U : ω → Prop) (hu : ∀ x, U x → P x) (hU : ε*size ω < num U) :
      ∃ y : α, True ∧ size ω/(d/ε) ≤ num (fun x => U x ∧ R x y) := by
    have h₁ : size α * (size ω/(d/ε)) ≤ ∑ y, num (fun x => U x ∧ R x y) := by
      have hr : num U * (size α/d) ≤ num (fun z : ω × α => U z.1 ∧ R z.1 z.2) := by
        rw [num_rect U R,num_mul]
        apply sum_le_sum
        intro i _
        by_cases hi : U i
        · rw [if_pos hi,if_pos hi]
          exact h _ (hu i hi)
        · rw [if_neg hi,if_neg hi]
      have e : num (fun z : ω × α => U z.1 ∧ R z.1 z.2) = ∑ y, num (fun x => U x ∧ R x y) := by
        simp only [num_sum,Fintype.sum_prod_type]
        rw [sum_comm]
      rw [← e]
      apply le_trans _ hr
      apply le_trans _ (mul_le_mul_of_nonneg_right hU.le (div_pos (size_pos α) hd).le)
      exact le_of_eq (by field_simp)
    obtain ⟨y,hy⟩ := good_point _ _ h₁
    exact ⟨y,trivial,hy⟩
  obtain ⟨Y,h₁,_,hh⟩ := greedy_cover P R _ _ (d/ε) (mul_nonneg hε.le (size_nonneg ω))
    (div_pos hd hε) h₀
  exact ⟨Y,h₁,hh⟩

end Cube
end Cyclic

end

/-! ## Rich -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

def rich (f : H → V) (δ : ℝ) (x : H) := δ*size H^2 ≤ squares f x

def runs (f : H → V) (x : H) (g : (H → V) × V) := f x = g.1 x + g.2

theorem rich_cover (f : H → V) (δ : ℝ) (hd : 0 < δ) :
    ∃ L : Finset ((H → V) × V), len L ≤ 8*(1/δ^2)+1 ∧
      (∀ g ∈ L, admissible f (1/δ^2) g) ∧
      num (fun x => rich f δ x ∧ ∀ g ∈ L, ¬ runs f x g) ≤ δ*size H := by
  have hn := size_pos H
  apply greedy_cover _ _ _ _ _ (by positivity) (by positivity)
  intro U hu hU
  have he : size H^3/(1/δ^2) ≤ energy U f := by
    apply le_trans _ (energy_lower U f (δ*size H^2) (fun x h => hu x h))
    rw [one_div,div_inv_eq_mul]
    have h' := mul_le_mul_of_nonneg_right hU.le
      (show 0 ≤ δ*size H^2 by positivity)
    linarith only [h']
  obtain ⟨g,hg,hs⟩ := graph_model U f _ (by positivity) he
  exact ⟨g,hg,hs⟩

def deriv (f : H → V) (a x : H) := f (x+a) - f x

def cubeZero (f : H → V) (x a b c : H) :=
  deriv f a x - deriv f a (x+b) = deriv f a (x+c) - deriv f a (x+b+c)

def inCube (A : H → Prop) (x a b c : H) :=
  A x ∧ A (x+a) ∧ A (x+b) ∧ A (x+a+b) ∧
    A (x+c) ∧ A (x+a+c) ∧ A (x+b+c) ∧ A (x+a+b+c)

def successful (A : H → Prop) (f : H → V) (x a b c : H) :=
  inCube A x a b c ∧ cubeZero f x a b c

def cubeCount (A : H → Prop) (f : H → V) :=
  num (fun z : H × H × H × H =>
      successful A f z.1 z.2.1 z.2.2.1 z.2.2.2)

def starts (A : H → Prop) (f : H → V) (x : H) :=
  num (fun z : H × H × H => successful A f x z.1 z.2.1 z.2.2)

theorem starts_le (A : H → Prop) (f : H → V) (x : H) :
    starts A f x ≤ size H^3 := by
  apply le_trans (num_le _)
  simp only [size_prod]
  exact le_of_eq (by ring)

theorem cubeCount_eq (A : H → Prop) (f : H → V) :
    cubeCount A f = ∑ x, starts A f x := by
  exact num_pairs (fun x (z : H × H × H) => successful A f x z.1 z.2.1 z.2.2)

theorem starts_bound (A : H → Prop) (f : H → V) (x : H) :
    starts A f x ≤ ∑ a, squares (deriv f a) x := by
  rw [starts,num_pairs (fun a (z : H × H) => successful A f x a z.1 z.2)]
  exact sum_le_sum (fun a _ => num_mono fun _ h => h.2)

theorem squares_le (f : H → V) (x : H) :
    squares f x ≤ size H^2 := by
  apply le_trans (num_le _)
  rw [size_prod,sq]

theorem rich_degrees (A : H → Prop) (f : H → V) (δ : ℝ) (hd : 0 < δ) (x : H) :
    starts A f x ≤ δ*size H^3 + num (fun a => rich (deriv f a) δ x)*size H^2 := by
  have hn := size_pos H
  apply le_trans (starts_bound _ _ _)
  rw [show δ*size H^3 = size H*(δ*size H^2) by ring]
  apply sum_upper
  · exact fun _ h => (not_le.mp h).le
  · exact fun a _ => le_add_of_nonneg_of_le (by positivity) (squares_le _ _)

end Cube
end Cyclic

end

/-! ## Edges -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

variable (A : H → Prop) (f : H → V) (δ : ℝ)
  (L : H → Finset ((H → V) × V))

def marked (x a : H) := ∃ g ∈ L a, runs (deriv f a) x g
def edge (x y : H) := marked f L x (y-x)
def misses (x a : H) := rich (deriv f a) δ x ∧ ¬ marked f L x a

theorem sum_misses (h : ∀ a, num (fun x => rich (deriv f a) δ x ∧
    ∀ g ∈ L a, ¬runs (deriv f a) x g) ≤ δ*size H) :
    ∑ x, num (misses f δ L x) ≤ δ*size H^2 := by
  simp only [num_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : H, δ*size H := by
      apply sum_le_sum
      intro a _
      rw [← num_sum]
      apply le_trans _ (h a)
      exact num_mono fun x hx => ⟨hx.1,fun g hg h' => hx.2 ⟨g,hg,h'⟩⟩
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; unfold size; ring

theorem edge_bound (x : H) :
    num (fun a => rich (deriv f a) δ x) ≤ num (edge f L x) + num (misses f δ L x) := by
  rw [num_split (fun a => rich (deriv f a) δ x) (marked f L x)]
  apply add_le_add _ le_rfl
  apply num_inj (fun a => a+x)
  · intro a h
    rw [edge,add_sub_cancel_right]
    exact h.2
  · exact fun _ _ _ _ e => add_right_cancel e

theorem edge_weight_point (hd : 0 < δ) (x : H) :
    starts A f x ^ 2 ≤ size H ^ 2 * (starts A f x * num (edge f L x)) +
      δ*size H^6 + num (misses f δ L x)*size H^5 := by
  have hn := size_pos H
  have h₁ := rich_degrees A f δ hd x
  have h₂ := starts_le A f x
  have hp : 0 ≤ starts A f x := num_nonneg _
  have h₃ := (mul_le_mul_of_nonneg_right (edge_bound f δ L x) (sq_nonneg (size H)))
  have h₄ := mul_le_mul_of_nonneg_left h₁ hp
  have h₅ := mul_le_mul_of_nonneg_left h₃ hp
  linarith only [h₄,h₅,mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ δ*size H^3 by positivity),
    mul_le_mul_of_nonneg_right h₂ (mul_nonneg (num_nonneg (misses f δ L x)) (sq_nonneg (size H)))]

theorem edge_weight (a : ℝ) (ha : 0 < a) (hd : 0 < δ)
    (h : ∀ c, num (fun x => rich (deriv f c) δ x ∧
      ∀ g ∈ L c, ¬runs (deriv f c) x g) ≤ δ*size H)
    (hs : a*size H^4 ≤ cubeCount A f) :
    (a^2-2*δ)*size H^5 ≤ ∑ x, starts A f x * num (edge f L x) := by
  have hn := size_pos H
  have ht := sum_le_sum (s:=univ) (fun x _ => edge_weight_point A f δ L hd x)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,← sum_mul] at ht
  have hd' := (pow_le_pow_left₀ (show 0 ≤ a*size H^4 by positivity) hs 2)
  rw [cubeCount_eq] at hd'
  have hc := (hd'.trans (sum_squares (starts A f))).trans (mul_le_mul_of_nonneg_left ht hn.le)
  have hm := mul_le_mul_of_nonneg_right (sum_misses f δ L h) (pow_nonneg hn.le 6)
  apply le_of_mul_le_mul_right _ (pow_pos hn 3)
  change ((∑ x, num (misses f δ L x))*size H^6) ≤ _ at hm
  unfold size at *
  linarith only [hc,hm]

end Cube
end Cyclic

end

/-! ## Neighborhood -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

def bad (E : ω → ω → Prop) (τ : ℝ) (a b : ω) := num (common E a b) < τ*size ω

def clean (E : ω → ω → Prop) (θ τ : ℝ) (t a : ω) :=
  E a t ∧ num (poor (neigh E t) (bad E τ) a) ≤ θ*size ω

theorem bad_sum (E : ω → ω → Prop) (τ : ℝ) (ht : 0 ≤ τ) (x : ω) :
    ∑ y, num (poor (neigh E y) (bad E τ) x) ≤ τ*size ω^2 := by
  simp only [num_sum]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : ω, τ * size ω := by
      apply sum_le_sum
      intro z _
      by_cases h : bad E τ x z
      · apply le_trans _ (le_of_lt (show num (common E x z) < τ * size ω from h))
        rw [← num_sum]
        exact num_mono fun _ a => ⟨a.1,a.2.1⟩
      · simp only [poor,h,and_false,if_false,sum_const_zero]
        exact mul_nonneg ht (size_nonneg _)
    _ = _ := by simp only [sum_const,nsmul_eq_mul,card_univ,size]; ring

theorem trim [Nonempty ω] (E : ω → ω → Prop) (θ ρ : ℝ)
    (hθ : 0 < θ) (hρ : 0 < ρ) (x : ω) :
    num (E x) ≤ num (fun t => clean E θ (ρ*θ) t x) + ρ*size ω := by
  let F := fun t => num (poor (neigh E t) (bad E (ρ*θ)) x)
  let A := fun t => F t ≤ θ*size ω
  rw [num_split (E x) A]
  apply add_le_add le_rfl
  apply le_of_mul_le_mul_right _ (mul_pos hθ (size_pos ω))
  rw [num_mul]
  have h : ∀ t, (if E x t ∧ ¬ A t then θ*size ω else 0) ≤ F t := by
    intro t
    split
    next he => exact (not_le.mp he.2).le
    next => exact num_nonneg _
  have e := (sum_le_sum (s:=univ) (fun t _ => h t)).trans
    (bad_sum E _ (mul_pos hρ hθ).le x)
  rw [show ρ*θ * size ω^2 = ρ*size ω*(θ*size ω) by ring] at e
  refine le_trans ?_ e
  apply sum_le_sum
  intro t _
  by_cases hh : E x t ∧ ¬A t <;> simp [hh]

theorem clean_pair (E : ω → ω → Prop) (θ τ : ℝ) (t a : ω) (h : clean E θ τ t a) :
    num (fun y => clean E θ τ t y ∧ bad E τ a y) ≤ θ*size ω :=
  (num_mono (fun _ he => ⟨h.1,he.1.1,he.2⟩ : ∀ y, clean E θ τ t y ∧ bad E τ a y →
       poor (neigh E t) (bad E τ) a y)).trans h.2

theorem restrict_mean [Nonempty ω] (E : ω → ω → Prop) (p : ω → ℝ)
    (θ ρ : ℝ) (hθ : 0 < θ) (hρ : 0 < ρ)
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ size ω^3)
    (h : (2*ρ)*size ω^5 ≤ ∑ x, p x*num (E x)) :
    ∃ t, ρ*size ω^4 ≤ ∑ x, if clean E θ (ρ*θ) t x then p x else 0 := by
  have h1 (x : ω) : p x*num (E x) ≤
      (∑ t, if clean E θ (ρ*θ) t x then p x else 0) + ρ*size ω^4 := by
    rw [← num_mul (fun t => clean E θ (ρ*θ) t x)]
    have hn := (size_nonneg ω)
    linarith only [mul_le_mul_of_nonneg_left (trim E θ ρ hθ hρ x) (hp x).1,
      mul_le_mul_of_nonneg_right (hp x).2 (mul_nonneg hρ.le hn)]
  apply good_point
  rw [sum_comm]
  have ht := h.trans (sum_le_sum (s:=univ) (fun x _ => h1 x))
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at ht
  unfold size at *
  linarith only [ht]

variable (A : H → Prop) (f : H → V)

def restricted (A : H → Prop) (f : H → V) (P : H → Prop) :=
  num (fun z : H × H × H × H =>
    P z.1 ∧ successful A f z.1 z.2.1 z.2.2.1 z.2.2.2)

theorem restriction (a θ : ℝ) (ha : 0 < a) (hθ : 0 < θ) (hs : a*size H^4 ≤ cubeCount A f) :
    let ρ := a^2/4
    let δ := a^2/8
    ∃ (L : H → Finset ((H → V) × V)) (t : H),
      (∀ c, len (L c) ≤ 8*(1/δ^2)+1 ∧
        ∀ g ∈ L c, admissible (deriv f c) (1/δ^2) g) ∧
      ρ*size H^4 ≤ restricted A f (clean (edge f L) θ (ρ*θ) t) := by
  let ρ := a^2/4
  let δ := a^2/8
  have hδ : 0 < δ := by unfold δ; positivity
  have hρ : 0 < ρ := by unfold ρ; positivity
  choose L h₀ h₁ h₂ using fun c => rich_cover (deriv f c) δ hδ
  have h3 := edge_weight A f δ L a ha hδ h₂ hs
  have h4 : (2*ρ)*size H^5 ≤ ∑ x, starts A f x * num (edge f L x) := by
    apply le_trans _ h3
    exact mul_le_mul_of_nonneg_right (by unfold ρ δ; linarith [sq_nonneg a])
      (pow_nonneg (size_nonneg H) 5)
  obtain ⟨t,ht⟩ := restrict_mean (edge f L) (starts A f) θ ρ hθ hρ
    (fun i => ⟨num_nonneg _,starts_le A f i⟩) h4
  refine ⟨L,t,fun c => ⟨h₀ c,h₁ c⟩,?_⟩
  rw [restricted,num_rect (clean (edge f L) θ (a^2/4*θ) t) (fun x (z : H × H × H) =>
    successful A f x z.1 z.2.1 z.2.2)]
  exact ht

end Cube
end Cyclic

end

/-! ## Reflect -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

abbrev Trip (H : Type) := H × H × H
abbrev Box (H : Type) := H × H × H × H

def plane (f : H → V) (x b c : H) := f x - f (x+b) - (f (x+c)-f (x+b+c))

omit [Fintype H] in
theorem zero_plane (f : H → V) (x a b c : H) :
    cubeZero f x a b c ↔ plane f (x+a) b c = plane f x b c := by
  rw [cubeZero]
  conv_lhs => rw [← sub_eq_zero]
  conv_rhs => rw [← sub_eq_zero]
  unfold plane deriv
  rw [show x+b+a=x+a+b by abel,show x+c+a=x+a+c by abel,show x+b+c+a=x+a+b+c by abel]
  abel_nf

omit [Fintype H] in
theorem rotate_zero (f : H → V) (x a b c : H) :
    cubeZero f x a b c → cubeZero f x c a b := by
  rw [zero_plane,zero_plane]
  intro he
  apply sub_eq_zero.mp
  have e : plane f (x+c) a b - plane f x a b = plane f (x+a) b c - plane f x b c := by
    unfold plane
    rw [show x+c+a=x+a+c by abel,show x+c+b=x+b+c by abel,
       show x+a+c+b=x+a+b+c by abel]
    abel
  rw [e,he,sub_self]

def half (f : H → V) (P : H → H → H → Prop) (u : Box H) :=
  P u.1 u.2.2.1 u.2.2.2 ∧ cubeZero f u.1 u.2.1 u.2.2.1 u.2.2.2

def full (f : H → V) (P : H → H → H → Prop) (u : Box H) :=
  half f P u ∧ P (u.1+u.2.1) u.2.2.1 u.2.2.2

def foot (f : H → V) (P : H → H → H → Prop) (r : Trip H) (u : H) :=
  P u r.2.1 r.2.2 ∧ plane f r.1 r.2.1 r.2.2 = plane f u r.2.1 r.2.2

variable (f : H → V) (P : H → H → H → Prop)

theorem split_lower :
    num (half f P) ≤ num (fun z : (Trip H) × H => foot f P z.1 z.2) := by
  apply num_inj (fun z => ((z.1+z.2.1,z.2.2),z.1))
  · exact fun z h => ⟨h.1,(zero_plane _ _ _ _ _).mp h.2⟩
  · rintro ⟨x,a,t⟩ ⟨y,b,s⟩ _ _ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨he,rfl⟩,rfl⟩ := e
    rw [add_left_cancel he]

theorem split_upper :
    num (fun a : Trip H × H × H => foot f P a.1 a.2.1 ∧ foot f P a.1 a.2.2) ≤
      num (full f P)*size H := by
  have h : num (fun a : Box H × H => full f P a.1) = num (full f P)*size H := by
    have hh := num_prod (full f P) (fun _ : H => True)
    rw [num_univ] at hh
    simpa only [and_true] using hh
  rw [← h]
  apply num_inj (fun a => ((a.2.1,a.2.2-a.2.1,a.1.2),a.1.1))
  · rintro ⟨⟨y,b,c⟩,x,x'⟩ ⟨⟨ha,hb⟩,hc,hd⟩
    dsimp only [full,half]
    rw [zero_plane,add_sub_cancel]
    exact ⟨⟨ha,hd.symm.trans hb⟩,hc⟩
  · rintro ⟨⟨z,u⟩,x,y⟩ ⟨⟨w,v⟩,i,j⟩ _ _ e
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl,h₁,rfl⟩,rfl⟩ := e
    rw [sub_left_inj.mp h₁]

theorem reflect (d : ℝ) (hd : 0 < d) (h : d*size H^4 ≤ num (half f P)) :
    d^2 * size H^4 ≤ num (full f P) := by
  have hn := size_pos H
  have e := ((pow_le_pow_left₀ (show 0 ≤ d*size H^4 by positivity)
    (h.trans (split_lower f P)) 2).trans (collisions (foot f P))).trans
    (mul_le_mul_of_nonneg_left (split_upper f P) (size_nonneg _))
  simp only [Trip,size_prod] at e
  apply le_of_mul_le_mul_right _ (pow_pos hn 4)
  linarith only [e]

theorem rotate (Q : H → H → H → Prop)
    (h : ∀ x a b c, P x b c → P (x+a) b c → Q x a b) :
    num (full f P) ≤ num (half f Q) := by
  apply num_inj (fun z => (z.1,z.2.2.2,z.2.1,z.2.2.1))
  · intro z hz
    exact ⟨h _ _ _ _ hz.1.1 hz.2,rotate_zero _ _ _ _ _ hz.1.2⟩
  · rintro ⟨x,a,b,c⟩ ⟨y,r,s,t⟩ _ _ he
    simp only [Prod.mk.injEq] at he
    rw [he.1,he.2.2.1,he.2.2.2,he.2.1]

theorem reflected (R : H → Prop) (d : ℝ) (hd : 0 < d)
    (h : d*size H^4 ≤ num (half f (fun x _ _ => R x))) :
    d^8 * size H^4 ≤ cubeCount R f := by
  let P₀ := fun x (_ _ : H) => R x
  let P₁ := fun x a (_ : H) => R x ∧ R (x+a)
  let P₂ := fun x b c => R x ∧ R (x+b) ∧ R (x+c) ∧ R (x+b+c)
  have h₀ := reflect f P₀ d hd h
  have h₁ := reflect f P₁ (d^2) (by positivity)
    (h₀.trans (rotate f P₀ P₁ (fun _ _ _ _ u v => ⟨u,v⟩)))
  have h₂ := reflect f P₂ ((d^2)^2) (by positivity)
    (h₁.trans (rotate f P₁ P₂ (fun _ _ _ _ u v => ⟨u.1,v.1,u.2,v.2⟩)))
  rw [show d^8 = ((d^2)^2)^2 by ring]
  apply h₂.trans
  apply num_mono
  rintro ⟨x,a,b,c⟩ ⟨⟨⟨h0,hb,hc,hbc⟩,hzero⟩,ha,hab,hac,habc⟩
  exact ⟨⟨h0,ha,hb,hab,hc,hac,hbc,habc⟩,hzero⟩

theorem restricted_power (A R : H → Prop) (d : ℝ) (hd : 0 < d)
    (h : d*size H^4 ≤ restricted A f R) :
    d^8*size H^4 ≤ cubeCount (fun x => R x ∧ A x) f := by
  apply reflected f _ d hd
  exact h.trans (num_mono (fun _ e => ⟨⟨e.1,e.2.1.1⟩,e.2.2⟩))

theorem vertices_large (R : H → Prop) (d : ℝ) (h : d*size H^4 ≤ cubeCount R f) :
    d*size H ≤ num R := by
  rw [cubeCount_eq] at h
  have hx : (∑ x, starts R f x) ≤ num R * size H^3 := by
    rw [num_mul]
    apply sum_le_sum
    intro x _
    split
    next => exact starts_le R f x
    next he =>
      simp [starts,num,successful,inCube,he]
  apply le_of_mul_le_mul_right _ (pow_pos (size_pos H) 3)
  linarith only [h,hx]

end Cube
end Cyclic

end

/-! ## Volume -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

variable [Nonempty ω] [Nonempty α] [Nonempty β]

def pr (P : ω → Prop) : ℝ := (Law.unif ω).probability P

theorem pr_num (P : ω → Prop) : pr P = num P / size ω :=
  (Law.unif_prob _)

theorem le_pr (P : ω → Prop) (a : ℝ) :
    a ≤ pr P ↔ a * size ω ≤ num P := by
  rw [pr_num, le_div_iff₀ (size_pos ω)]

theorem pr_le (P : ω → Prop) (a : ℝ) :
    pr P ≤ a ↔ num P ≤ a * size ω := by
  rw [pr_num, div_le_iff₀ (size_pos ω)]

theorem pr_mono {P Q : ω → Prop} (h : ∀ i, P i → Q i) : pr P ≤ pr Q :=
  Law.probability_mono _ h

theorem pr_congr {P Q : ω → Prop} (h : ∀ i, P i ↔ Q i) : pr P = pr Q :=
  congrArg pr (funext fun i => propext (h i))

theorem pr_not (P : ω → Prop) : pr (fun i => ¬P i) = 1-pr P := Law.prob_not _ _

theorem pr_range (P : ω → Prop) : 0 ≤ pr P ∧ pr P ≤ 1 :=
  ⟨by rw [pr_num]; exact div_nonneg (num_nonneg _) (size_nonneg _),Law.probability_le_one _ _⟩

theorem pr_exists {P : ω → Prop} (h : 0 < pr P) : ∃ i, P i := by
  rw [pr,← Law.event_mass] at h
  obtain ⟨i,_,he⟩ := (Law.map_support _ _ _).mp h
  exact ⟨i,by simpa [Law.eventVar] using he⟩

theorem conjunction (P Q : ω → Prop) : pr P ≤ pr (fun i => P i ∧ Q i) + pr (fun i => ¬Q i) := by
  rw [pr_num,pr_num,pr_num,← add_div]
  apply div_le_div_of_nonneg_right _ (size_nonneg _)
  rw [num_split P Q]
  exact add_le_add le_rfl (num_mono fun i h => h.2)

theorem union_bound (P Q : ω → Prop) :
    pr (fun i => P i ∨ Q i) ≤ pr P + pr Q := by
  rw [pr_num,pr_num,pr_num,← add_div]
  apply div_le_div_of_nonneg_right _ (size_nonneg _)
  simp only [num_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases h : P i <;> by_cases he : Q i <;> simp [h,he]

omit [Nonempty α] in
theorem pr_union (P : α → ω → Prop) :
    pr (fun i => ∃ a, P a i) ≤ ∑ a, pr (P a) := by
  simp only [pr_num,← sum_div]
  apply div_le_div_of_nonneg_right _ (size_nonneg _)
  simp only [num_sum]
  conv_rhs => rw [sum_comm]
  apply sum_le_sum
  intro i _
  by_cases he : ∃ a, P a i
  · obtain ⟨a,ha⟩ := he
    have h := single_le_sum (s:=univ) (f:=fun b => if P b i then (1:ℝ) else 0)
      (fun b _ => by split <;> norm_num) (mem_univ a)
    rw [if_pos ha] at h
    rw [if_pos (show ∃ a, P a i from ⟨a,ha⟩)]
    exact h
  · rw [if_neg he]
    exact sum_nonneg fun _ _ => by split <;> norm_num

omit [Nonempty α] in
theorem pr_union_bound {P : α → ω → Prop} {c : ℝ} (h : ∀ a, pr (P a) ≤ c) :
    pr (fun i => ∃ a, P a i) ≤ size α*c :=
  (pr_union P).trans ((sum_le_sum (s:=univ) (fun a _ => h a)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul]; rfl))

theorem pr_pair (P : ω → α → Prop) :
    pr (fun z : ω × α => P z.1 z.2) = (Law.unif ω).avg (fun x => pr (P x)) := by
  simp only [pr_num,Fintype.card_prod,Nat.cast_mul,num_pairs,Law.avg,Law.unif,size,← mul_sum,← sum_div]
  field_simp

theorem pr_pair_rev (P : ω → α → Prop) :
    pr (fun z : ω × α => P z.1 z.2) = (Law.unif α).avg (fun y => pr (fun x => P x y)) := by
  rw [show pr (fun z : ω × α => P z.1 z.2) = pr (fun z : α × ω => P z.2 z.1) by
    rw [pr_num,pr_num,size_prod,size_prod,mul_comm]
    simp only [num_sum,Fintype.sum_prod_type]
    rw [sum_comm]]
  exact pr_pair (fun y x => P x y)

theorem pr_fubini (P : ω → α → Prop) {b : ℝ} (h : ∀ i, b ≤ pr (P i)) :
    b ≤ pr (fun z : ω × α => P z.1 z.2) := by
  rw [pr_pair]
  exact Law.le_avg _ (fun i _ => h i)

theorem pr_partial (U : ω → Prop) (P : ω → α → Prop) {b : ℝ}
    (h : ∀ i, U i → b ≤ pr (P i)) :
    pr U*b ≤ pr (fun z : ω × α => P z.1 z.2) := by
  rw [pr_pair,pr,Law.probability,← Law.avg_mul]
  apply Law.avg_mono
  intro i _
  split
  next hi => rw [one_mul]; exact h i hi
  next => rw [zero_mul]; exact (pr_range _).1

end Cube
end Cyclic

end

/-! ## Vertex -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

variable [Nonempty ω] [Nonempty α]

theorem pr_equiv (e : ω ≃ ω) (P : ω → Prop) :
    pr (fun x => P (e x)) = pr P := by
  rw [pr_num,pr_num,num_sum,num_sum]
  exact congrArg (fun v => v/size ω)
    (Equiv.sum_comp e (fun x => if P x then (1:ℝ) else 0))

theorem pr_shift (P : H → Prop) (a : H) :
    pr (fun x => P (x+a)) = pr P := pr_equiv (Equiv.addRight a) P

theorem pr_add (P : H → Prop) (a : H) :
    pr (fun x => P (a+x)) = pr P := pr_equiv (Equiv.addLeft a) P

theorem pr_sub (P : H → Prop) (a : H) :
    pr (fun x => P (a-x)) = pr P := pr_equiv (Equiv.subLeft a) P

theorem pr_shift_sub (P : H → Prop) (a : H) :
    pr (fun x => P (x-a)) = pr P := by simpa only [sub_eq_add_neg] using pr_shift P (-a)

theorem pr_pad (P : ω → Prop) (α : Type) [Fintype α] [Nonempty α] :
    pr (fun z : ω × α => P z.1) = pr P := by
  rw [pr_pair_rev (fun i (_ : α) => P i),Law.avg_const]

theorem pr_subtract {P Q : ω → Prop} {d e : ℝ} (h : d ≤ pr P)
    (h' : pr (fun i => P i ∧ ¬Q i) ≤ e) :
    d-e ≤ pr (fun i => P i ∧ Q i) := by
  rw [pr_num,num_split P Q,add_div] at h
  rw [pr_num] at h' ⊢
  linarith only [h,h']

theorem pr_replace {P Q : ω → Prop} {d e : ℝ} (h : d ≤ pr P)
    (h' : pr (fun i => ¬Q i) ≤ e) :
    d-e ≤ pr (fun i => P i ∧ Q i) := pr_subtract h ((pr_mono fun _ x => x.2).trans h')

theorem pr_seeds (P : ω → Prop) (R : ω → α → Prop) (ε d : ℝ)
    (hε : 0 < ε) (hd : 0 < d) (h : ∀ x, P x → d ≤ pr (R x)) :
    ∃ Y : Finset α, len Y ≤ 1/d/ε+1 ∧
      pr (fun x => P x ∧ ∀ y ∈ Y, ¬R x y) ≤ ε := by
  obtain ⟨Y,hY,h'⟩ := seeds P R ε (1/d) hε (by positivity) (fun i hi => by
    rw [one_div,div_inv_eq_mul,mul_comm]
    exact (le_pr _ _).mp (h i hi))
  exact ⟨Y,hY,(pr_le _ _).mpr h'⟩

abbrev Idx := Bool × Bool × Bool

theorem idx_size : size Idx = 8 := by norm_num [size,Idx,Fintype.card_prod]

def addAt (u : Bool) (a : H) := if u then a else 0

def shift (i : Idx) (w : Trip H) :=
  addAt i.1 w.1 + addAt i.2.1 w.2.1 + addAt i.2.2 w.2.2

def vertex (i : Idx) (u : Box H) := u.1 + shift i u.2

omit [Fintype H] in
theorem vertex_add (i : Idx) (x y : Box H) :
    vertex i (x+y) = vertex i x + vertex i y := by
  have hh (u : Bool) (a b : H) : addAt u (a+b) = addAt u a+addAt u b := by
    cases u <;> simp [addAt]
  simp only [vertex,shift,Prod.fst_add,Prod.snd_add,hh]
  abel

theorem pr_vertex (P : H → Prop) (i : Idx) :
    pr (fun x => P (vertex i x)) = pr P := by
  unfold vertex
  rw [pr_pair_rev (fun x w => P (x+shift i w))]
  simp only [pr_shift,Law.avg_const]

def internal (A : H → Prop) (q : Box H) : Prop := ∀ i, A (vertex i q)

omit [Fintype H] in
theorem vtx {A : H → Prop} (x a b c : H) :
    internal A (x,a,b,c) ↔ inCube A x a b c := by
  simp only [internal,Idx,Prod.forall,Bool.forall_bool,vertex,shift,addAt,
    Bool.false_eq_true,if_true,if_false,zero_add,add_zero,inCube,add_assoc]
  tauto

def valid (A : H → Prop) (f : H → V) (q : Box H) :=
  internal A q ∧ cubeZero f q.1 q.2.1 q.2.2.1 q.2.2.2

theorem valid_count (A : H → Prop) (f : H → V) :
    num (valid A f) = cubeCount A f := by
  apply num_congr
  rintro ⟨x,a,b,c⟩
  rw [valid,vtx]
  exact Iff.rfl

omit [AddCommGroup H] in
theorem box_size : size (Box H) = size H^4 := by
  simp only [Box,size_prod]
  ring

omit [Nonempty α] in
theorem all_but {R : α → ω → Prop} {e : ℝ}
    (h : ∀ i, pr (fun x => ¬ R i x) ≤ e) :
    pr (fun x => ¬∀ i, R i x) ≤ size α * e := by
  simp only [not_forall]
  exact pr_union_bound (P := fun i x => ¬R i x) h

theorem pr_or_more {P Q : ω → Prop} {e d : ℝ} (hP : pr (fun x => ¬ P x) ≤ e)
    (hQ : pr (fun x => P x ∧ ¬ Q x) ≤ d) :
    pr (fun x => ¬ Q x) ≤ e+d := by
  have h' : ∀ x, ¬Q x → ¬P x ∨ (P x ∧ ¬Q x) := by
    intro x hx
    by_cases hr : P x
    · exact Or.inr ⟨hr,hx⟩
    · exact Or.inl hr
  exact (pr_mono h').trans ((union_bound _ _).trans (add_le_add hP hQ))

theorem good_vertices (A : H → Prop) {e : ℝ} (h : pr (fun x => ¬ A x) ≤ e) :
    pr (fun c => ¬ internal A c) ≤ 8*e := by
  rw [← idx_size]
  apply all_but (R := fun i c => A (vertex i c))
  intro i
  rw [pr_vertex (fun x => ¬ A x)]
  exact h

end Cube
end Cyclic

end

/-! ## Select -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

theorem with_default [Nonempty ω] (P : ω → Prop) (R : ω → H → Prop)
    (ε d : ℝ) (hε : 0 < ε) (hd : 0 < d) (h : ∀ x, P x → d ≤ pr (R x)) :
    ∃ (T : Finset H) (s : ω → H), len T ≤ 1/d/ε+2 ∧
      (∀ x, s x ∈ T) ∧ (∀ x, R x 0 → s x = 0) ∧
      pr (fun x => P x ∧ ¬R x (s x)) ≤ ε := by
  obtain ⟨Y,hY,hf⟩ := pr_seeds P R ε d hε hd h
  have select (x : ω) : ∃ s ∈ insert 0 Y, (R x 0 → s = 0) ∧ (¬ R x s → ∀ u ∈ Y, ¬R x u) := by
    by_cases ha : R x 0
    · exact ⟨0,mem_insert_self _ _,fun _ => rfl,fun he => (he ha).elim⟩
    by_cases hb : ∃ y ∈ Y, R x y
    · obtain ⟨y,hy,hxy⟩ := hb
      exact ⟨y,mem_insert_of_mem hy,fun h₀ => (ha h₀).elim,fun he => (he hxy).elim⟩
    exact ⟨0,mem_insert_self _ _,fun _ => rfl,fun _ y hy he => hb ⟨y,hy,he⟩⟩
  choose s hs ht using select
  refine ⟨insert 0 Y,s,?_,hs,fun x => (ht x).1,?_⟩
  · linarith only [len_insert 0 Y,hY]
  · exact (pr_mono (fun x e => ⟨e.1,(ht x).2 e.2⟩)).trans hf

theorem shift_set (A : H → Prop) (ε d : ℝ) (hε : 0 < ε) (hd : 0 < d) (h : d ≤ pr A) :
    ∃ (T : Finset H) (s : H → H), len T ≤ 1/d/ε+2 ∧
      (∀ x, s x ∈ T) ∧ (∀ x, A x → s x = 0) ∧
      pr (fun x => ¬ A (x+s x)) ≤ ε := by
  obtain ⟨T,s,hT,hs,h0,hF⟩ := with_default (fun _ : H => True) (fun x t => A (x+t))
    ε d hε hd (fun x _ => (pr_add A x).symm ▸ h)
  refine ⟨T,s,hT,hs,fun x hx => h0 x (by rw [add_zero]; exact hx),?_⟩
  simpa only [true_and] using hF

def compatible (E : H → H → Prop) (f : H → V) (A : H → Prop) (τ : ℝ)
    (s : H → H) (q c : Box H) :=
  valid A f (q+c) ∧ ∀ i, ¬bad E τ (vertex i q+s (vertex i q)) (vertex i (q+c))

variable (E : H → H → Prop) (f : H → V) (A : H → Prop) (τ θ : ℝ)

theorem match_shift (s : H → H) (q : Box H)
    (hA : ∀ x, A x → pr (fun y => A y ∧ bad E τ x y) ≤ θ)
    (hs : internal (fun x => A (x+s x)) q)
    (d : ℝ) (hd : d ≤ pr (valid A f)) :
    d-8*θ ≤ pr (compatible E f A τ s q) := by
  apply pr_subtract (P := fun c => valid A f (q+c)) (Q := fun c =>
    ∀ i, ¬ bad E τ (vertex i q+s (vertex i q)) (vertex i (q+c)))
  · rw [pr_add]
    exact hd
  let F := fun i (c : Box H) => A (vertex i (q+c)) ∧
    bad E τ (vertex i q+s (vertex i q)) (vertex i (q+c))
  have h₁ (i : Idx) : pr (F i) ≤ θ := by
    let P := fun y => A y ∧ bad E τ (vertex i q+s (vertex i q)) y
    rw [show F i = fun c => P (vertex i (q+c)) from rfl,pr_add (fun c => P (vertex i c)),pr_vertex]
    exact hA _ (hs i)
  have h₂ := pr_union_bound h₁
  rw [idx_size] at h₂
  apply le_trans _ h₂
  apply pr_mono
  intro c hc
  have he := hc.2
  simp only [not_forall,not_not] at he
  obtain ⟨i,hi⟩ := he
  exact ⟨i,hc.1.1 i,hi⟩

end Cube
end Cyclic

end

/-! ## Connect -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

def linked (E : H → H → Prop) (s : H → H) (t : Box H → Box H)
    (i : Idx) (q : Box H) (u : H) :=
  common E (vertex i q + s (vertex i q)) (vertex i (q+t q)) (vertex i q+u)

variable (E : H → H → Prop) (f : H → V) (A : H → Prop)
  (τ : ℝ) (s : H → H) (t : Box H → Box H)

theorem link_one (U : Box H → Prop) (i : Idx) (ε : ℝ)
    (he : 0 < ε) (ht : 0 < τ) (h : ∀ q, U q → compatible E f A τ s q (t q)) :
    ∃ Y : Finset H, len Y ≤ 1/τ/ε+1 ∧
      pr (fun q => U q ∧ ¬ ∃ u ∈ Y, linked E s t i q u) ≤ ε := by
  have e (q : Box H) (hq : U q) : τ ≤ pr (linked E s t i q) := by
    unfold linked
    rw [pr_add]
    exact (le_pr _ _).mpr (le_of_not_gt ((h q hq).2 i))
  obtain ⟨Y,hY,h'⟩ := pr_seeds U (linked E s t i) _ _ he ht e
  exact ⟨Y,hY, (pr_mono (fun _ x => ⟨x.1,fun u hu he => x.2 ⟨u,hu,he⟩⟩)).trans h'⟩

def linked_all (Y : Idx → Finset H) (q : Box H) :=
  valid A f (q+t q) ∧ ∀ i, ∃ u ∈ Y i, linked E s t i q u

theorem link_all (ε d : ℝ) (he : 0 < ε) (ht : 0 < τ)
    (hU : pr (fun q => ¬ compatible E f A τ s q (t q)) ≤ d) :
    ∃ Y : Idx → Finset H, (∀ i, len (Y i) ≤ 1/τ/ε+1) ∧
      pr (fun q => ¬ linked_all E f A s t Y q) ≤ d+8*ε := by
  let U := fun q => compatible E f A τ s q (t q)
  choose Y hY h using fun i => link_one E f A τ s t U i ε he ht (fun _ u => u)
  refine ⟨Y,hY,pr_or_more hU ?_⟩
  have h₁ := pr_union_bound (P:=fun i q => U q ∧ ¬ ∃ u ∈ Y i, linked E s t i q u) h
  rw [idx_size] at h₁
  apply le_trans _ h₁
  apply pr_mono
  intro q hq
  by_contra hv
  apply hq.2
  exact ⟨hq.1.1,fun i => by_contra fun h' => hv ⟨i,hq.1,h'⟩⟩

def shiftCost (a e : ℝ) := 1/a/e+2

theorem connect (d ε : ℝ) (hd : 0 < d) (he : 0 < ε) (ht : 0 < τ)
    (hA : ∀ x, A x → pr (fun y => A y ∧ bad E τ x y) ≤ d/16)
    (h : d ≤ pr (valid A f)) :
    ∃ (B : Finset H) (T : Finset (Box H)) (Y : Idx → Finset H)
      (s : H → H) (t : Box H → Box H),
      len B ≤ shiftCost d ε ∧ len T ≤ shiftCost (d/2) ε ∧
      (∀ i, len (Y i) ≤ shiftCost τ ε) ∧ (∀ x, s x ∈ B) ∧ (∀ x, A x → s x = 0) ∧
      (∀ q, t q ∈ T) ∧ pr (fun q => ¬ linked_all E f A s t Y q) ≤ 17*ε := by
  have hv : d ≤ pr A := by
    rw [le_pr,box_size,valid_count] at h
    exact (le_pr _ _).mpr (vertices_large f A d h)
  obtain ⟨B,s,hB,hs,hs0,hF⟩ := shift_set A ε d he hd hv
  let P := internal (fun x => A (x+s x))
  have hl (q : Box H) (hp : P q) : d/2 ≤ pr (compatible E f A τ s q) :=
    (show d/2 ≤ d-8*(d/16) by linarith).trans (match_shift E f A τ (d/16) s q hA hp _ h)
  obtain ⟨T,t,hT,ht',_,hc⟩ := with_default P (compatible E f A τ s) ε (d/2)
    he (by positivity) hl
  have h₁ := pr_or_more (P:=P) (Q:=fun q => compatible E f A τ s q (t q))
    (good_vertices _ hF) hc
  obtain ⟨Y,hY,h₂⟩ := link_all E f A τ s t _ _ he ht h₁
  refine ⟨B,T,Y,s,t,hB,hT,fun i => (hY i).trans ?_,hs,hs0,ht',?_⟩
  · unfold shiftCost
    linarith
  · linarith only [h₂]

end Cube
end Cyclic

end

/-! ## Vocabulary -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

omit [Fintype H] in
def vocab (S : Finset V) (n : ℕ) : Finset V :=
  (n • insert 0 S) - (n • insert 0 S)

variable {S : Finset V} {r n m : ℕ} {x y : V}

theorem len_vocab (S : Finset V) (n : ℕ) :
    len (vocab S n) ≤ (len S+1)^(n+n) := by
  have h := (len_sum (insert 0 S) n).trans
    (pow_le_pow_left₀ (len_nonneg _) (len_insert 0 S) n)
  rw [pow_add]
  exact (len_sub _ _).trans (mul_self_le_mul_self (len_nonneg _) h)

theorem zero_list (S : Finset V) (n : ℕ) : (0:V) ∈ n • insert 0 S := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    simpa only [add_zero] using add_mem_add ih (mem_insert_self (0:V) S)

theorem vocab_zero (S : Finset V) (n : ℕ) : (0:V) ∈ vocab S n := by
  simpa only [vocab,sub_self] using sub_mem_sub (zero_list S n) (zero_list S n)

theorem vocab_mem (hx : x ∈ S) : x ∈ vocab S 1 := by
  simp only [vocab,one_smul]
  simpa only [sub_zero] using sub_mem_sub (show x ∈ insert 0 S from mem_insert_of_mem hx) (mem_insert_self (0:V) S)

theorem voc_neg (hx : x ∈ vocab S n) : -x ∈ vocab S n := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
  rw [neg_sub]
  exact sub_mem_sub hb ha

theorem voc_add (hx : x ∈ vocab S n) (hy : y ∈ vocab S m) :
    x+y ∈ vocab S (n+m) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hy
  rw [vocab,add_smul,show a-b+(u-v)=a+u-(b+v) by abel]
  exact sub_mem_sub (add_mem_add ha hu) (add_mem_add hb hv)

theorem voc_sub (hx : x ∈ vocab S n) (hy : y ∈ vocab S m) :
    x-y ∈ vocab S (n+m) := by
  rw [sub_eq_add_neg]
  exact voc_add hx (voc_neg hy)

theorem voc_le (hn : n ≤ m) (hx : x ∈ vocab S n) : x ∈ vocab S m := by
  simpa only [add_zero,Nat.add_sub_of_le hn] using voc_add hx (vocab_zero S (m-n))

omit [Fintype H] in
def spoken (S : Finset V) (n : ℕ) (f : H → V) := ∀ x, f x ∈ vocab S n

omit [Fintype H] in
theorem spoken_defect {f : H → V} (hf : spoken S n f) (x y : H) :
    defect f x y ∈ vocab S (n+n+n) := voc_sub (voc_add (hf x) (hf y)) (hf _)

omit [AddCommGroup H] in
theorem spoken_range {f : H → V} (hf : spoken S n f) :
    values f ⊆ vocab S n := by
  intro z hz
  obtain ⟨x,_,rfl⟩ := mem_image.mp hz
  exact hf x

omit [AddCommGroup H] in
theorem from_range {f : H → V} (hf : values f ⊆ vocab S n) :
    spoken S n f := fun x => hf (value_mem f x)

theorem speaks_defects {f : H → V} (hf : spoken S n f) :
    defects f ⊆ vocab S (n+n+n) := by
  intro z hz
  obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hz
  exact spoken_defect hf _ _

theorem graph_voice {f : H → V} {K : ℝ} {g : (H → V) × V}
    (hg : admissible f K g) (hf : spoken S n f) :
    spoken S (n+n) g.1 ∧ g.2 ∈ vocab S n := by
  have h := spoken_range hf
  refine ⟨?_,h hg.2.2.2⟩
  intro x
  obtain ⟨a,ha,b,hb,e⟩ := mem_sub.mp (hg.2.2.1 (value_mem _ x))
  rw [← e]
  exact voc_sub (h ha) (h hb)

end Cube
end Cyclic

end

/-! ## Families -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

variable {S : Finset V} {P Q : Finset (H → V)} {m n : ℕ} {R T : ℝ}
variable {x : H} {v w : V}

def hits (P : Finset (H → V)) (x : H) (v : V) := ∃ p ∈ P, p x = v

structure Window (S : Finset V) (R : ℝ) (n : ℕ) (P : Finset (H → V)) : Prop where
  one : 1 ≤ R
  count : len P ≤ R
  cost : ∀ p ∈ P, len (defects p) ≤ R
  voice : ∀ p ∈ P, spoken S n p

theorem Window.pos (hp : Window S R n P) : 0 < R := zero_lt_one.trans_le hp.one

theorem Window.relax (hp : Window S R n P) (h : R ≤ T) (e : n ≤ m) : Window S T m P :=
  ⟨hp.one.trans h,hp.count.trans h,fun p a => (hp.cost p a).trans h,
  fun p a x => voc_le e (hp.voice p a x)⟩

theorem Window.sub (hp : Window S R n P) (hq : Window S T m Q) :
    Window S (R*T) (n+m) (P-Q) := by
  refine ⟨one_le_mul_of_one_le_of_one_le hp.one hq.one,(len_sub P Q).trans
    (mul_le_mul hp.count hq.count (len_nonneg _) hp.pos.le),?_,?_⟩
  · intro z hz
    obtain ⟨p,ha,q,hb,rfl⟩ := mem_sub.mp hz
    have h : defects (p-q) ⊆ defects p - defects q := by
      intro w hw
      obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_image.mp hw
      have e : defect (p-q) u v = defect p u v - defect q u v := by
        simp only [defect,Pi.sub_apply]
        abel
      change defect (p-q) u v ∈ _
      rw [e]
      exact sub_mem_sub (defect_mem _ _ _) (defect_mem _ _ _)
    exact ((len_mono h).trans (len_sub _ _)).trans
      (mul_le_mul (hp.cost p ha) (hq.cost q hb) (len_nonneg _) hp.pos.le)
  · intro z hz
    obtain ⟨p,ha,q,hb,rfl⟩ := mem_sub.mp hz
    exact fun x => voc_sub (hp.voice p ha x) (hq.voice q hb x)

theorem Window.add (hp : Window S R n P) (hq : Window S T m Q) :
    Window S (R*T) (n+m) (P+Q) := by
  refine ⟨one_le_mul_of_one_le_of_one_le hp.one hq.one,(len_add P Q).trans
    (mul_le_mul hp.count hq.count (len_nonneg _) hp.pos.le),?_,?_⟩
  · intro z hz
    obtain ⟨p,ha,q,hb,rfl⟩ := mem_add.mp hz
    have h : defects (p+q) ⊆ defects p + defects q := by
      intro w hw
      obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_image.mp hw
      have e : defect (p+q) u v = defect p u v + defect q u v := by
        simp only [defect,Pi.add_apply]
        abel
      change defect (p+q) u v ∈ _
      rw [e]
      exact add_mem_add (defect_mem _ _ _) (defect_mem _ _ _)
    exact ((len_mono h).trans (len_add _ _)).trans
      (mul_le_mul (hp.cost p ha) (hq.cost q hb) (len_nonneg _) hp.pos.le)
  · intro z hz
    obtain ⟨p,ha,q,hb,rfl⟩ := mem_add.mp hz
    exact fun x => voc_add (hp.voice p ha x) (hq.voice q hb x)

theorem Window.union (hp : Window S R n P) (hq : Window S T n Q) :
    Window S (R+T) n (P∪Q) := by
  have h₁ : R ≤ R+T := le_add_of_nonneg_right hq.pos.le
  have h₂ : T ≤ R+T := le_add_of_nonneg_left hp.pos.le
  refine ⟨hp.one.trans h₁,(len_union P Q).trans (add_le_add hp.count hq.count),?_,?_⟩
  · intro p a
    exact (mem_union.mp a).elim (fun h => (hp.cost p h).trans h₁) (fun h => (hq.cost p h).trans h₂)
  · intro p a
    exact (mem_union.mp a).elim (hp.voice p) (hq.voice p)

theorem Window.witness (hp : Window S R n P) (h : hits P x v) :
    v ∈ vocab S n := by
  obtain ⟨p,hp',rfl⟩ := h
  exact hp.voice _ hp' x

omit [Fintype H] [AddCommGroup H] [AddCommGroup V] in
theorem hits.mono (h : hits P x v) (h' : P ⊆ Q) : hits Q x v := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨p,h' hp,rfl⟩

omit [AddCommGroup H] in
theorem hits.sub (hp : hits P x v) (hq : hits Q x w) : hits (P-Q) x (v-w) := by
  obtain ⟨p,hp',rfl⟩ := hp
  obtain ⟨q,hq',rfl⟩ := hq
  exact ⟨_,sub_mem_sub hp' hq',rfl⟩

omit [AddCommGroup H] in
theorem hits.add (hp : hits P x v) (hq : hits Q x w) : hits (P+Q) x (v+w) := by
  obtain ⟨p,hp',rfl⟩ := hp
  obtain ⟨q,hq',rfl⟩ := hq
  exact ⟨_,add_mem_add hp' hq',rfl⟩

def fixed (H : Type) [Fintype H] (A : Finset V) : Finset (H → V) := A.image (fun a _ => a)

theorem fixed_small {A : Finset V} (hr : 1 ≤ R) (h : len A ≤ R) (ha : A ⊆ vocab S n) :
    Window S R n (fixed H A) := by
  refine ⟨hr,(len_image _ _).trans h,?_,?_⟩
  · intro p hp
    obtain ⟨a,_,rfl⟩ := mem_image.mp hp
    have hc : defects (fun _ : H => a) ⊆ {a} := by
      intro u hu
      obtain ⟨z,_,rfl⟩ := mem_image.mp hu
      simp [defect]
    exact (len_mono hc).trans (by simpa [len] using hr)
  · intro p hp
    obtain ⟨a,ha',rfl⟩ := mem_image.mp hp
    exact fun _ => ha ha'

omit [AddCommGroup H] [AddCommGroup V] in
theorem hits_fixed {A : Finset V} (hv : v ∈ A) : hits (fixed H A) x v :=
  ⟨_,mem_image_of_mem (fun a _ => a) hv,rfl⟩

end Cube
end Cyclic

end

/-! ## Alternating -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

variable {S : Finset V} {P Q : Finset (H → V)} {m n : ℕ} {R T : ℝ}
variable {x : H} {v w : V}

def alt {I : Type} [Sub I] (w : Idx → I) : I :=
  ((w (false,false,false) - w (false,false,true)) -
    (w (false,true,false) - w (false,true,true))) -
  ((w (true,false,false) - w (true,false,true)) -
    (w (true,true,false) - w (true,true,true)))

def eight {I : Type} [Sub I] (v : I) := alt (fun _ => v)

def delta (f : H → V) (q : Box H) := alt (fun i => f (vertex i q))

omit [Fintype H] in
theorem delta_planes (f : H → V) (x a b c : H) :
    delta f (x,a,b,c) = plane f x b c - plane f (x+a) b c := by
  simp only [delta,alt,vertex,shift,addAt,plane,Bool.false_eq_true,if_true,if_false,
    zero_add,add_zero,add_assoc]
  abel

omit [Fintype H] in
theorem delta_zero (f : H → V) (x a b c : H) :
    delta f (x,a,b,c) = 0 ↔ cubeZero f x a b c := by
  rw [delta_planes,zero_plane,sub_eq_zero,eq_comm]

omit [Fintype H] in
theorem delta_deriv (f : H → V) (x a b c : H) :
    delta f (x,a,b,c) = -plane (deriv f a) x b c := by
  rw [delta_planes]
  unfold plane deriv
  rw [show x+b+a=x+a+b by abel,show x+c+a=x+a+c by abel,show x+b+c+a=x+a+b+c by abel]
  abel

theorem alt_sub (u v : Idx → V) : alt (fun i => u i - v i) = alt u - alt v := by
  simp only [alt,sub_eq_add_neg,neg_add,neg_neg]
  abel

theorem alt_add (u v : Idx → V) : alt (fun i => u i + v i) = alt u + alt v := by
  simp only [alt,sub_eq_add_neg,neg_add,neg_neg]
  abel

omit [Fintype H] in
theorem delta_sub (f g : H → V) (q : Box H) :
    delta (f-g) q = delta f q - delta g q := alt_sub _ _

theorem alt_vocab (w : Idx → V) (h : ∀ i, w i ∈ vocab S n) :
    alt w ∈ vocab S (n*8) := by
  rw [show n*8 = n+n+(n+n)+(n+n+(n+n)) by omega]
  exact voc_sub (voc_sub (voc_sub (h _) (h _)) (voc_sub (h _) (h _)))
    (voc_sub (voc_sub (h _) (h _)) (voc_sub (h _) (h _)))

omit [Fintype H] in
theorem delta_spoken {f : H → V} (h : spoken S n f) : spoken S (n*8) (delta f) :=
  fun q => alt_vocab (fun i => f (vertex i q)) (fun _ => h _)

theorem alt_window (L : Idx → Finset (H → V)) (h : ∀ i, Window S R n (L i)) :
    Window S (R^8) (n*8) (alt L) := by
  rw [show n*8 = n+n+(n+n)+(n+n+(n+n)) by omega,
      show R^8 = R*R*(R*R)*(R*R*(R*R)) by ring]
  exact ((h _ |>.sub (h _)).sub ((h _).sub (h _))).sub
    (((h _).sub (h _)).sub ((h _).sub (h _)))

omit [AddCommGroup H] in
theorem alt_hits {L : Idx → Finset (H → V)} (u : Idx → V)
    (h : ∀ i, hits (L i) x (u i)) : hits (alt L) x (alt u) :=
  (((h _).sub (h _)).sub ((h _).sub (h _))).sub (((h _).sub (h _)).sub ((h _).sub (h _)))

variable {I : Type} [AddCommGroup I] [Fintype I]

def pull (P : Finset (H → V)) (a : I → H) :=
  P.image (fun p => p ∘ a)

theorem Window.pull (hp : Window S R n P) (a : I → H)
    (ha : ∀ x y, a (x+y)=a x+a y) : Window S R n (pull P a) := by
  refine ⟨hp.one,(len_image _ _).trans hp.count,?_,?_⟩
  · intro q hq
    obtain ⟨p,hm,rfl⟩ := mem_image.mp hq
    apply le_trans _ (hp.cost p hm)
    apply len_mono
    intro w hw
    obtain ⟨⟨u,v⟩,_,rfl⟩ := mem_image.mp hw
    simp only [defect,Function.comp_apply,ha]
    exact defect_mem p (a u) (a v)
  · intro q hq
    obtain ⟨p,hm,rfl⟩ := mem_image.mp hq
    exact fun i => hp.voice _ hm _

omit [Fintype H] [AddCommGroup H] [AddCommGroup I] [AddCommGroup V] in
theorem hits.pull (a : I → H) (i : I) (h : hits P (a i) v) : hits (pull P a) i v := by
  obtain ⟨p,hm,rfl⟩ := h
  exact ⟨p ∘ a,mem_image_of_mem (fun p => p ∘ a) hm,rfl⟩

end Cube
end Cyclic

end

/-! ## EdgeFunctions -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

variable {S : Finset V} {P Q : Finset (H → V)} {m n : ℕ} {R T : ℝ}
variable {x : H} {v w : V}

def translateRow (b : H) (p : (H → V) × V) (z : H) := p.1 (z+b) + p.2

theorem translated_defect (p : (H → V) × V) (b : H) :
    len (defects (translateRow b p)) ≤ len (defects p.1)^2 := by
  let F := fun x => x + p.1 b + p.2
  have h : defects (translateRow b p) ⊆ (defects p.1 - defects p.1).image F := by
    intro w hw
    obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hw
    refine mem_image.mpr ⟨_,sub_mem_sub (defect_mem p.1 (i+b) (j+b))
      (defect_mem p.1 (i+j+b) b),?_⟩
    simp only [F,defect,translateRow,show i+b+(j+b)=i+j+b+b by abel]
    abel
  rw [pow_two]
  exact ((len_mono h).trans (len_image _ F)).trans (len_sub _ _)

theorem shifted_edge {f : H → V} {K : ℝ} {p : (H → V) × V} {a : H}
    (hp : admissible (deriv f a) K p) (hf : spoken S 1 f) (b : H) :
    spoken S 6 (translateRow b p) := by
  have hd : spoken S 2 (deriv f a) := by
    intro x
    have ht := voc_sub (hf (x+a)) (hf x)
    exact ht
  have h := graph_voice hp hd
  intro z
  have ht := voc_add (h.1 (z+b)) h.2
  exact ht

def edgeList (L : H → Finset ((H → V) × V)) (B Y : Finset H) :=
  (B ×ˢ Y).biUnion (fun z => (L (z.2-z.1)).image (translateRow z.1))

variable {L : H → Finset ((H → V) × V)} {f : H → V} {B Y : Finset H} {J : ℝ}

theorem edge_window (hf : spoken S 1 f) (hj : 1 ≤ J) (hr : 1 ≤ R) (ht : 1 ≤ T)
    (hL : ∀ a, len (L a) ≤ 8*J+1 ∧ ∀ g ∈ L a, admissible (deriv f a) J g)
    (hB : len B ≤ R) (hY : len Y ≤ T) :
    Window S (R*T*(8*J+1)+limitD J ^ 2) 6 (edgeList L B Y) := by
  have hj' : 1 ≤ R*T*(8*J+1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hr ht) (by linarith)
  refine ⟨by linarith only [hj',sq_nonneg (limitD J)],?_,?_,?_⟩
  · have h : len (edgeList L B Y) ≤ len (B ×ˢ Y)*(8*J+1) :=
      len_biUnion _ _ (fun i _ => (len_image _ _).trans (hL _).1)
    rw [len_prod] at h
    apply le_trans h
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hB hY (len_nonneg _) (by linarith))
      (by linarith : 0 ≤ 8*J+1)).trans (le_add_of_nonneg_right (sq_nonneg _))
  · intro g hg
    obtain ⟨i,_,he⟩ := mem_biUnion.mp hg
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    have h := (hL _).2 p hp
    exact ((translated_defect _ _).trans (pow_le_pow_left₀ (len_nonneg _) h.2.1 2)).trans
      (le_add_of_nonneg_left (by linarith only [hj']))
  · intro g hg
    obtain ⟨i,_,he⟩ := mem_biUnion.mp hg
    obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact shifted_edge ((hL _).2 _ hp) hf _

theorem represented_step {a b z : H} (ha : a ∈ B) (hb : b ∈ Y)
    (h : edge f L (z+a) (z+b)) :
    hits (edgeList L B Y) z (f (z+b)-f (z+a)) := by
  rw [edge,show z+b-(z+a)=b-a by abel] at h
  obtain ⟨p,hp,e⟩ := h
  refine ⟨translateRow a p,mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,
    mem_image_of_mem _ hp⟩,?_⟩
  simpa only [runs,deriv,translateRow,show z+a+(b-a)=z+b by abel] using e.symm

end Cube
end Cyclic

end

/-! ## Links -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

variable {S : Finset V} {P Q : Finset (H → V)} {m n : ℕ} {R T : ℝ}
variable {x : H} {v w : V}

def slots (L : H → Finset ((H → V) × V)) (B : Finset H) (C : Finset (Box H))
    (Y : Idx → Finset H) (i : Idx) :=
  pull (edgeList L (C.image (vertex i)) (Y i) - edgeList L B (Y i)) (vertex i)

def linksCost (J r t u : ℝ) :=
  ((t*u*(8*J+1)+limitD J^2)*(r*u*(8*J+1)+limitD J^2))^8

variable {L : H → Finset ((H → V) × V)} {f : H → V} {J r t u : ℝ}
  {B : Finset H} {C : Finset (Box H)} {Y : Idx → Finset H}
  {s : H → H} {d : Box H → Box H} {A : H → Prop}

theorem links_window (hf : spoken S 1 f) (hj : 1 ≤ J) (hr : 1 ≤ r)
    (ht : 1 ≤ t) (hu : 1 ≤ u)
    (hL : ∀ a, len (L a) ≤ 8*J+1 ∧ ∀ g ∈ L a, admissible (deriv f a) J g)
    (hB : len B ≤ r) (hC : len C ≤ t) (hY : ∀ i, len (Y i) ≤ u) :
    Window S (linksCost J r t u) 96 (alt (slots L B C Y)) := by
  have h (i : Idx) := ((edge_window hf hj ht hu hL
    ((len_image C (vertex i)).trans hC) (hY i)).sub
    (edge_window hf hj hr hu hL hB (hY i))).pull (vertex i) (vertex_add i)
  exact alt_window (slots L B C Y) h

def offset (f : H → V) (s : H → H) (x : H) := f (x+s x)

theorem links_hit (hs : ∀ x, s x ∈ B) (hd : ∀ q, d q ∈ C)
    {q : Box H} (h : linked_all (edge f L) f A s d Y q) :
    hits (alt (slots L B C Y)) q (delta (offset f s) q) := by
  have he (i : Idx) : hits (slots L B C Y i) q
      (offset f s (vertex i q)-f (vertex i (q+d q))) := by
    obtain ⟨u,hu,h0,h1⟩ := h.2 i
    rw [vertex_add] at h1 ⊢
    have hp := represented_step (mem_image_of_mem (vertex i) (hd q)) hu h1
    have hq := represented_step (hs _) hu h0
    have hr := hits.pull (vertex i) q (hp.sub hq)
    rw [show f (vertex i q+u) - f (vertex i q+vertex i (d q)) -
        (f (vertex i q+u) - f (vertex i q+s (vertex i q))) =
        offset f s (vertex i q)-f (vertex i q+vertex i (d q)) by unfold offset; abel] at hr
    exact hr
  have hm := alt_hits _ he
  rw [alt_sub (fun i => offset f s (vertex i q)) (fun i => f (vertex i (q+d q)))] at hm
  have hz : delta f (q+d q) = 0 :=
    (delta_zero f _ _ _ _).mpr h.1.2
  change hits _ q (delta (offset f s) q - delta f (q+d q)) at hm
  rwa [hz,sub_zero] at hm

theorem shiftCost_one {a e : ℝ} (ha : 0 < a) (he : 0 < e) : 1 ≤ shiftCost a e := by
  unfold shiftCost
  have : 0 ≤ 1/a/e := by positivity
  linarith

def startCost (a ε : ℝ) :=
  let δ := a^2/8
  let ρ := a^2/4
  let d₀ := ρ^8
  linksCost (1/δ^2) (shiftCost d₀ ε) (shiftCost (d₀/2) ε) (shiftCost (ρ*(d₀/16)) ε)

theorem initial_window (A : H → Prop) (f : H → V) (hf : spoken S 1 f)
    (a ε : ℝ) (ha : 0 < a) (ha' : a ≤ 1) (he : 0 < ε)
    (hc : a*size H^4 ≤ cubeCount A f) :
    ∃ (g : H → V) (P : Finset (Box H → V)),
      spoken S 1 g ∧ Window S (startCost a ε) 96 P ∧
      (a^2/4)^8 ≤ pr (fun x => A x ∧ g x=f x) ∧
      pr (fun q => ¬hits P q (delta g q)) ≤ 17*ε := by
  let ρ := a^2/4
  let δ := a^2/8
  let d := ρ^8
  let θ := d/16
  have hr : 0 < ρ := by unfold ρ; positivity
  have hd : 0 < d := pow_pos hr _
  have hθ : 0 < θ := by unfold θ; positivity
  have hj : 1 ≤ 1/δ^2 := by
    have e : 0 < δ := by unfold δ; positivity
    have h : δ ≤ 1 := by unfold δ; nlinarith
    rw [le_div_iff₀ (by positivity),one_mul]
    exact pow_le_one₀ e.le h
  obtain ⟨L,w,hL,hw⟩ := restriction A f a θ ha hθ hc
  let E := edge f L
  let U := fun x => clean E θ (ρ*θ) w x ∧ A x
  have hr' : d*size H^4 ≤ cubeCount U f := restricted_power f _ _ ρ hr hw
  have hv : d ≤ pr (valid U f) := by rw [le_pr,box_size,valid_count]; exact hr'
  have hz (x : H) (hx : U x) : pr (fun y => U y ∧ bad E (ρ*θ) x y) ≤ θ := by
    rw [pr_le]
    exact (num_mono fun y h => ⟨h.1.1,h.2⟩).trans (clean_pair _ _ _ _ _ hx.1)
  obtain ⟨B,C,Y,s,t,hB,hC,hY,hs,h₀,ht,hw'⟩ :=
    connect E f U (ρ*θ) d ε hd he (by positivity) hz hv
  have hw₀ := links_window hf hj (shiftCost_one hd he)
    (shiftCost_one (by show 0 < d/2; positivity) he)
    (shiftCost_one (mul_pos hr hθ) he) hL hB hC hY
  refine ⟨offset f s,_,fun x => hf _,hw₀,?_,?_⟩
  · have h₁ : d ≤ pr U := (le_pr _ _).mpr (vertices_large f _ _ hr')
    exact h₁.trans (pr_mono fun x h => ⟨h.2,by simp only [offset,h₀ x h,add_zero]⟩)
  · exact (pr_mono (fun q h h' => h (links_hit hs ht h'))).trans hw'

end Cube
end Cyclic

end

/-! ## Atoms -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

variable [Nonempty ω]
variable {D R : ℝ}

theorem pr_claim {X : Type} (S : Finset X) (P : X → ω → Prop)
    (hr : 0 < R) (hs : len S ≤ R) (hd : 0 < D)
    (h : 1/D ≤ pr (fun x => ∃ y ∈ S, P y x)) :
    ∃ y ∈ S, 1/(D*R) ≤ pr (P y) := by
  obtain ⟨x,y,hy,_⟩ := pr_exists ((one_div_pos.mpr hd).trans_le h)
  have hne : Nonempty S := ⟨⟨y,hy⟩⟩
  have h₁ : size S ≤ R := by simpa [size,len] using hs
  have h₂ : size S*(1/(D*R)) ≤ ∑ z : S, pr (P z.val) := by
    apply (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 1/(D*R))).trans
    rw [show R*(1/(D*R)) = 1/D by field_simp]
    apply h.trans
    apply le_trans _ (pr_union (fun i : S => P i.val))
    apply pr_mono
    rintro i ⟨u,hu,he⟩
    exact ⟨⟨u,hu⟩,he⟩
  obtain ⟨i,hi⟩ := good_point (fun z : S => pr (P z.val)) (1/(D*R)) h₂
  exact ⟨i,i.property,hi⟩

def often {X : Type} (D : ℝ) (a : ω → X) : Finset X :=
  (univ.image a).filter fun v => 1/D ≤ pr (fun i => a i=v)

theorem in_often {X : Type} {a : ω → X} {x : X} (hd : 0 < D)
    (h : 1/D ≤ pr (fun i => a i=x)) : x ∈ often D a := by
  obtain ⟨i,hi⟩ := pr_exists ((one_div_pos.mpr hd).trans_le h)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_univ i,hi⟩,h⟩

theorem len_often {X : Type} (a : ω → X) (hd : 0 < D) : len (often D a) ≤ D := by
  let A := often D a
  let B := fun (u : A) (i : ω) => a i = u.val
  have hv (u : A) : (1/D)*size ω ≤ num (B u) :=
    (le_pr _ _).mp (mem_filter.mp u.property).2
  have he := num_slice_bound B (fun _ => True) _ (fun x _ => hv x)
  have hh : num (fun z : A × ω => B z.1 z.2) ≤ size ω := by
    apply num_range _ Prod.snd
    rintro ⟨u,x⟩ ⟨v,y⟩ h₁ h₂ e
    change x=y at e
    subst y
    exact Prod.ext (Subtype.ext (h₁.symm.trans h₂)) rfl
  have hu := he.trans hh
  rw [num_univ,← mul_assoc,← div_eq_mul_one_div] at hu
  have hm := (le_of_mul_le_mul_right (hu.trans_eq (one_mul (size ω)).symm) (size_pos _))
  have ha := (div_le_iff₀ hd).mp hm
  simpa only [A,one_mul,size,Fintype.card_coe,len] using ha

omit [AddCommGroup V] in
theorem frequent_word {X : Type} (S : Finset X) (a : X → ω → V)
    (hr : 0 < R) (hs : len S ≤ R) (hd : 0 < D)
    (v : V) (h : 1/D ≤ pr (fun x => ∃ y ∈ S, a y x=v)) :
    ∃ y ∈ S, v ∈ often (D*R) (a y) := by
  obtain ⟨y,hy,e⟩ := pr_claim S (fun z i => a z i=v) hr hs hd h
  exact ⟨y,hy,in_often (by positivity) e⟩

theorem pr_true (ω : Type) [Fintype ω] [Nonempty ω] : pr (fun _ : ω => True) = 1 := by
  rw [pr_num,num_univ,div_self (size_pos ω).ne']

end Cube
end Cyclic

end

/-! ## Eliminate -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

variable {S : Finset V} {P Q : Finset (H → V)} {m n : ℕ} {R T : ℝ}
variable {x : H} {v w : V}

def errors (P : Finset (H → V)) := P.biUnion defects

theorem Window.errors_bound (hp : Window S R n P) :
    len (errors P) ≤ R*R :=
  (len_biUnion P defects hp.cost).trans (mul_le_mul_of_nonneg_right hp.count hp.pos.le)

theorem Window.errors_words (hp : Window S R n P) : errors P ⊆ vocab S (n+n+n) := by
  intro e he
  obtain ⟨p,ha,hb⟩ := mem_biUnion.mp he
  exact speaks_defects (hp.voice _ ha) hb

theorem in_errors {p : H → V} (ha : p ∈ P) (x y : H) :
    defect p x y ∈ errors P := mem_biUnion.mpr ⟨p,ha,defect_mem p x y⟩

def charge (D R : ℝ) := D*(R*(R*R))

theorem charge_one {D : ℝ} (hd : 1 ≤ D) (hr : 1 ≤ R) : 1 ≤ charge D R :=
  one_le_mul_of_one_le_of_one_le hd
    (one_le_mul_of_one_le_of_one_le hr (one_le_mul_of_one_le_of_one_le hr hr))

variable [Nonempty ω] {D : ℝ}

theorem lock (hp : Window S R n P) (hd : 0 < D) (A : ω → Prop) (x : H)
    (L : ω → H) (v : ω → V)
    (h : 1/D ≤ pr (fun i => A i ∧ hits P (x+L i) (v i))) :
    ∃ p ∈ P, ∃ d ∈ errors P, 1/(charge D R) ≤
      pr (fun i => A i ∧ v i = p x - d + p (L i)) := by
  let B := P ×ˢ errors P
  let T := fun (z : (H → V) × V) i => A i ∧ v i = z.1 x - z.2 + z.1 (L i)
  have hr := hp.pos
  have hB : len B ≤ R*(R*R) := by
    rw [len_prod]
    exact mul_le_mul hp.count hp.errors_bound (len_nonneg _) hr.le
  have h₁ : 1/D ≤ pr (fun i => ∃ z ∈ B, T z i) := by
    apply h.trans
    apply pr_mono
    rintro i ⟨ha,p,hp',he⟩
    exact ⟨(p,defect p x (L i)),mem_product.mpr ⟨hp',in_errors hp' _ _⟩,
      ha,by rw [← he]; dsimp [defect]; abel⟩
  obtain ⟨⟨p,d⟩,he,hg⟩ := pr_claim B T (by positivity) hB hd h₁
  exact ⟨p,(mem_product.mp he).1,d,(mem_product.mp he).2,hg⟩

def seen (P : Finset (H → V)) (L : ω → H) (D : ℝ) :=
  P.biUnion fun p => often D (p ∘ L)

theorem Window.seen_bound (hp : Window S R n P) (L : ω → H) (hd : 0 < D) :
    len (seen P L D) ≤ R*D := by
  apply le_trans _ (mul_le_mul_of_nonneg_right hp.count hd.le)
  exact len_biUnion P _ (fun _ _ => len_often _ hd)

theorem Window.seen_words (hp : Window S R n P) (L : ω → H) (D : ℝ) :
    seen P L D ⊆ vocab S n := by
  intro e he
  obtain ⟨p,h₁,h₂⟩ := mem_biUnion.mp he
  obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_filter.mp h₂).1
  exact hp.voice p h₁ _

variable {I : Type} [Fintype I] [AddCommGroup I]

def eliminate (P : Finset (H → V)) (B : I → H) (L : ω → H) (D R : ℝ) :=
  pull P B - fixed I (errors P) + fixed I (seen P L (charge D R))

def cutCost (D R : ℝ) := R*(R*R)*(R*charge D R)

theorem Window.cut (hp : Window S R n P) (hd : 1 ≤ D) (B : I → H)
    (hb : ∀ x y, B (x+y)=B x+B y) (L : ω → H) :
    Window S (cutCost D R) (n+(n+n+n)+n) (eliminate P B L D R) := by
  have hc := charge_one hd hp.one
  exact ((hp.pull _ hb).sub
    (fixed_small (one_le_mul_of_one_le_of_one_le hp.one hp.one)
    hp.errors_bound hp.errors_words)).add
    (fixed_small (one_le_mul_of_one_le_of_one_le hp.one hc)
    (hp.seen_bound L (zero_lt_one.trans_le hc)) (hp.seen_words _ _))

omit [AddCommGroup I] in
theorem eliminate_hits (hp : Window S R n P) (hd : 1 ≤ D) (B : I → H)
    (L : ω → H) (a : I) (v : V) (h : 1/D ≤ pr (fun i => hits P (B a+L i) v)) :
    hits (eliminate P B L D R) a v := by
  obtain ⟨p,hp',d,hd',he⟩ := lock hp (zero_lt_one.trans_le hd) (fun _ => True) (B a) L
    (fun _ => v) (by simpa only [true_and] using h)
  have hw : v-(p (B a)-d) ∈ seen P L (charge D R) := by
    apply mem_biUnion.mpr
    refine ⟨p,hp',in_often (zero_lt_one.trans_le (charge_one hd hp.one)) ?_⟩
    apply he.trans
    apply pr_mono
    intro i hi
    rw [hi.2,add_sub_cancel_left]
    rfl
  have h₁ : hits (pull P B) a (p (B a)) := hits.pull B a ⟨p,hp',rfl⟩
  have h₂ := (h₁.sub (hits_fixed hd')).add (hits_fixed hw)
  rw [add_sub_cancel] at h₂
  exact h₂

end Cube
end Cyclic

end

/-! ## Splitting -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

variable {S : Finset V} {P Q : Finset (H → V)} {m n : ℕ} {R T : ℝ}
variable {x : H} {v w : V}

def base : Idx := (false,false,false)
def mask (i : Idx) (t : Trip H) : Trip H :=
  (addAt i.1 t.1,addAt i.2.1 t.2.1,addAt i.2.2 t.2.2)

def piece (i : Idx) (q : Box H) (v : Trip H) : Box H :=
  (vertex i q,v-mask i q.2)

omit [Fintype H] in
theorem mask_add (i : Idx) (t u : Trip H) : mask i (t+u) = mask i t + mask i u := by
  have hh (j : Bool) (a b : H) : addAt j (a+b) = addAt j a+addAt j b := by
    cases j <;> simp [addAt]
  simp only [mask,Prod.fst_add,Prod.snd_add,hh]
  rfl

omit [Fintype H] in
theorem piece_add (i : Idx) (a b : Box H) (u v : Trip H) :
    piece i (a+b) (u+v) = piece i a u + piece i b v := by
  rw [piece,piece,piece,vertex_add,Prod.snd_add,mask_add]
  exact Prod.ext rfl (by simp only [Prod.snd_add]; abel)

omit [Fintype H] in
theorem piece_base (x : H) (t v : Trip H) : piece base (x,t) v = (x,v) := by
  simp only [piece,base,vertex,mask,shift,addAt,if_false,Bool.false_eq_true,
    add_zero,Prod.mk_zero_zero,sub_zero]

omit [Fintype H] in
theorem axis_one (f : H → V) (x a b c u : H) :
    delta f (x,a,b,c) = delta f (x,u,b,c) - delta f (x+a,u-a,b,c) := by
  simp only [delta_planes,add_assoc,add_sub_cancel]
  abel

omit [Fintype H] in
theorem axis_two (f : H → V) (x a b c v : H) :
    delta f (x,a,b,c) = delta f (x,a,v,c) - delta f (x+b,a,v-b,c) := by
  simp only [delta_deriv,plane,show x+b+(v-b)=x+v by abel]
  abel

omit [Fintype H] in
theorem axis_three (f : H → V) (x a b c w : H) :
    delta f (x,a,b,c) = delta f (x,a,b,w) - delta f (x+c,a,b,w-c) := by
  simp only [delta_deriv,plane,show x+c+(w-c)=x+w by abel,
    show x+c+b=x+b+c by abel,show x+b+c+(w-c)=x+b+w by abel]
  abel

omit [Fintype H] in
theorem split_cube (f : H → V) (q : Box H) (u : Trip H) :
    delta f q = alt (fun i => delta f (piece i q u)) := by
  obtain ⟨x,a,b,c⟩ := q
  obtain ⟨r,s,t⟩ := u
  rw [axis_one f x a b c r,axis_two f x r b c s,axis_two f (x+a) (r-a) b c s,
    axis_three f x r s c t,axis_three f (x+b) r (s-b) c t,
    axis_three f (x+a) (r-a) s c t,axis_three f (x+a+b) (r-a) (s-b) c t]
  simp only [alt,piece,mask,vertex,shift,addAt,if_false,if_true,Bool.false_eq_true,
    zero_add,add_zero,sub_zero,add_assoc,Prod.mk_sub_mk]

omit [Fintype H] in
theorem compare_cubes (f : H → V) (q q' : Box H) (v : Trip H) :
    delta f q - delta f q' =
      alt (fun i => delta f (piece i q v)-delta f (piece i q' v)) := by
  rw [split_cube f q v,split_cube f q' v]
  exact (alt_sub _ _).symm

end Cube
end Cyclic

end

/-! ## GoodBases -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

variable {S : Finset V} {P Q : Finset (H → V)} {m n : ℕ} {R T : ℝ}
variable {x : H} {v w : V}

variable (P₀ : Finset (Box H → V)) (g : H → V)

def fails (q : Box H) := ¬ hits P₀ q (delta g q)
def reliable (x : H) := pr (fun t : Trip H => fails P₀ g (x,t)) ≤ 1/100
def ready (x : H) (u : Trip H) := ∀ i, i ≠ base → reliable P₀ g (vertex i (x,u))

theorem base_count : pr (fun x => ¬ reliable P₀ g x) ≤ 100 * pr (fails P₀ g) := by
  have h : pr (fun x => ¬ reliable P₀ g x)*(1/100) ≤ pr (fails P₀ g) :=
    pr_partial (fun x => ¬ reliable P₀ g x) (fun x u => fails P₀ g (x,u))
      fun _ hx => (not_le.mp hx).le
  linarith

theorem uniform_vertex (P : H → Prop) (x : H) (i : Idx) (hi : i ≠ base) :
    pr (fun t : Trip H => P (vertex i (x,t))) = pr P := by
  have first (v w : Bool) :
      pr (fun t : Trip H => P (vertex (true,v,w) (x,t))) = pr P := by
    rw [pr_pair_rev (fun a z => P (vertex (true,v,w) (x,a,z)))]
    have h (z : H × H) : pr (fun a => P (vertex (true,v,w) (x,a,z))) = pr P := by
      simp only [vertex,shift,addAt,if_true,← add_assoc x]
      have he (a u t : H) : x + a + u + t = x+(u+t)+a := by abel
      simp only [he]
      exact pr_add P _
    simp only [h,Law.avg_const]
  cases i with
  | mk a z =>
    obtain ⟨b,c⟩ := z
    cases a
    · cases b
      · cases c
        · exact (hi rfl).elim
        · simp only [vertex,shift,addAt,if_false,Bool.false_eq_true,if_true,add_zero,zero_add]
          rw [pr_pair (fun (_ : H) (z : H × H) => P (x+z.2)),pr_pair (fun (_ : H) c => P (x+c)), Law.avg_const]
          simp only [pr_add,Law.avg_const]
      · simp only [vertex,shift,addAt,if_false,Bool.false_eq_true,if_true,zero_add]
        let U := fun b a => P (x+(b+addAt c a))
        change pr (fun t : Trip H => U t.2.1 t.2.2) = _
        rw [pr_pair (fun (_ : H) (z : H × H) => U z.1 z.2),Law.avg_const,pr_pair_rev U]
        have he (a : H) : pr (fun b => U b a) = pr P :=
          (pr_shift (fun b => P (x+b)) (addAt c a)).trans (pr_add P x)
        simp only [he,Law.avg_const]
    · exact first b c

theorem count_nonbase : size {i : Idx // i ≠ base} = 7 := by
  have h : Fintype.card {i : Idx // i ≠ base} = 7 := by
    rw [Fintype.card_subtype_compl (fun i => i = base)]
    simp [Idx,Fintype.card_prod]
  rw [size,h]
  norm_num

theorem ready_prob (x : H) (h : pr (fails P₀ g) ≤ 1/70000) :
    pr (fun u => ¬ready P₀ g x u) ≤ 1/100 := by
  let bad₀ := fun a => ¬ reliable P₀ g a
  let Q := fun (i : {i : Idx // i ≠ base}) (t : Trip H) => bad₀ (vertex i (x,t))
  have he (i : {i : Idx // i ≠ base}) :
      pr (Q i) ≤ 100 * pr (fails P₀ g) :=
    (uniform_vertex bad₀ x i i.property).le.trans (base_count P₀ g)
  have hh := pr_union_bound he
  rw [count_nonbase] at hh
  refine (pr_mono ?_).trans (hh.trans (by linarith))
  intro u hu
  unfold ready at hu
  push Not at hu
  obtain ⟨i,hi,hb⟩ := hu
  exact ⟨⟨i,hi⟩,hb⟩

theorem ready_at (x : H) (h : pr (fails P₀ g) ≤ 1/70000) :
    99/100 ≤ pr (ready P₀ g x) := by
  have hh := ready_prob P₀ g x h
  rw [pr_not] at hh
  linarith

theorem reliable_piece (x : H) (u : Trip H) (i : Idx) (hi : i ≠ base)
    (h : ready P₀ g x u) : pr (fun v => fails P₀ g (piece i (x,u) v)) ≤ 1/100 := by
  unfold piece
  rw [pr_shift_sub (fun v => fails P₀ g (vertex i (x,u),v))]
  exact h i hi

end Cube
end Cyclic

end

/-! ## Compare -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

variable {S : Finset V} {P Q : Finset (H → V)} {m n : ℕ} {R T : ℝ}
variable {x : H} {v w : V}

def zeros (H V : Type) [Fintype H] [AddCommGroup V] :=
  fixed H ({0} : Finset V)

theorem zero_window (S : Finset V) (n : ℕ) : Window S 1 n (zeros H V) :=
  fixed_small le_rfl (by simp [len]) (singleton_subset_iff.mpr (vocab_zero S n))

omit [AddCommGroup H] in
theorem zero_hit (x : H) : hits (zeros H V) x 0 := hits_fixed (mem_singleton_self _)

variable {I : Type} [AddCommGroup I] [Fintype I]
def peel (P : Finset (H × I → V)) (D R : ℝ) :=
  eliminate P (fun x => (x,0)) (fun y => (0,y)) D R

theorem Window.peel {P : Finset (H × I → V)} {D : ℝ}
    (hp : Window S R n P) (hd : 1 ≤ D) :
    Window S (cutCost D R) (n+(n+n+n)+n) (peel P D R) :=
  hp.cut hd _ (by intro x y; simp [Prod.mk_add_mk]) _

theorem peel_hit {P : Finset (H × I → V)} {D : ℝ}
    (hp : Window S R n P) (hd : 1 ≤ D) (x : H) (v : V)
    (h : 1/D ≤ pr (fun y => hits P (x,y) v)) :
    hits (peel P D R) x v := by
  apply eliminate_hits hp hd _ _ x v
  simpa only [Prod.mk_add_mk,add_zero,zero_add] using h

abbrev Pair (H : Type) := Box H × Trip H
abbrev Block (H : Type) := Pair H × Trip H

def leftCube (q : Pair H) := q.1
def rightCube (q : Pair H) : Box H := (q.1.1,q.2)

def side (i : Idx) (B : Pair H → Box H) (z : Block H) :=
  piece i (B z.1) z.2

omit [Fintype H] in
theorem side_add (i : Idx) (B : Pair H → Box H) (h : ∀ q r, B (q+r)=B q+B r)
    (u v : Block H) : side i B (u+v) = side i B u + side i B v := by
  simp only [side,Prod.fst_add,Prod.snd_add,h,piece_add]

variable (P₀ : Finset (Box H → V)) (g : H → V)

def sideTest (i : Idx) :=
  (pull P₀ (side i leftCube) - pull P₀ (side i rightCube)) ∪ zeros (Block H) V

theorem side_window (hp : Window S R n P₀) (i : Idx) :
    Window S (R*R+1) (n+n) (sideTest P₀ i) :=
  ((hp.pull _ (side_add i _ (fun _ _ => rfl))).sub
   (hp.pull _ (side_add i _ (fun _ _ => rfl)))).union (zero_window _ _)

def contrast (q : Pair H) (i : Idx) (u : Trip H) :=
  delta g (side i leftCube (q,u)) - delta g (side i rightCube (q,u))

theorem comparison_rate (x : H) (t u : Trip H)
    (ht : ready P₀ g x t) (hu : ready P₀ g x u) (i : Idx) :
    let q : Pair H := ((x,t),u)
    pr (fun v => ¬hits (sideTest P₀ i) (q,v) (contrast g q i v)) ≤ 2/100 := by
  let q : Pair H := ((x,t),u)
  by_cases he : i=base
  · subst i
    have hh (v : Trip H) : hits (sideTest P₀ base) (q,v) (contrast g q base v) := by
      simp only [contrast,side,leftCube,rightCube,q,piece_base,sub_self]
      exact (zero_hit _).mono subset_union_right
    have h₁ : pr (fun v => hits (sideTest P₀ base) (q,v) (contrast g q base v)) = 1 :=
      (pr_congr (fun v => iff_true_intro (hh v))).trans (pr_true _)
    change pr (fun v => ¬hits (sideTest P₀ base) (q,v) (contrast g q base v)) ≤ _
    rw [pr_not,h₁]
    norm_num
  apply le_trans _ ((union_bound _ _).trans
    ((add_le_add (reliable_piece _ _ _ _ _ he ht) (reliable_piece _ _ _ _ _ he hu)).trans
      (by norm_num : (1:ℝ)/100+1/100 ≤ 2/100)))
  apply pr_mono
  intro v h
  by_contra hm
  push Not at hm
  apply h
  have h₁ : hits P₀ (side i leftCube (q,v)) (delta g (side i leftCube (q,v))) :=
    not_not.mp hm.1
  have h₂ : hits P₀ (side i rightCube (q,v)) (delta g (side i rightCube (q,v))) :=
    not_not.mp hm.2
  exact ((hits.pull (side i leftCube) (q,v) h₁).sub
    (hits.pull (side i rightCube) (q,v) h₂)).mono subset_union_left

def pairList (R : ℝ) := peel (alt (sideTest P₀)) 2 ((R*R+1)^8)

def pairCost (R : ℝ) := cutCost 2 ((R*R+1)^8)

theorem pair_window (hp : Window S R n P₀) :
    Window S (pairCost R) (n*80) (pairList P₀ R) := by
  have h := (alt_window _ (side_window _ hp)).peel (by norm_num : (1:ℝ) ≤ 2)
  rw [show (n+n)*8+((n+n)*8+(n+n)*8+(n+n)*8)+(n+n)*8=n*80 by omega] at h
  exact h

theorem pair_hits (hp : Window S R n P₀) (x : H) (t u : Trip H)
    (ht : ready P₀ g x t) (hu : ready P₀ g x u) :
    hits (pairList P₀ R) ((x,t),u) (delta g (x,t)-delta g (x,u)) := by
  apply peel_hit (alt_window _ (side_window _ hp)) (by norm_num : (1:ℝ) ≤ 2)
  let q : Pair H := ((x,t),u)
  let A := fun i v => hits (sideTest P₀ i) (q,v) (contrast g q i v)
  have h := all_but (R:=A) (comparison_rate _ _ x t u ht hu)
  rw [idx_size,pr_not] at h
  have ha : 1/2 ≤ pr (fun v => ∀ i, A i v) := by linarith only [h]
  refine ha.trans (pr_mono ?_)
  intro v hv
  rw [compare_cubes _ _ _ v]
  exact alt_hits _ hv

end Cube
end Cyclic

end

/-! ## Repair -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

variable {S : Finset V} {P Q : Finset (H → V)} {m n : ℕ} {R T : ℝ}
variable {x : H} {v w : V}

theorem price_ge {D : ℝ} (hd : 0 ≤ D) (hr : 1 ≤ R) : D ≤ charge D R :=
  le_mul_of_one_le_right hd (one_le_mul_of_one_le_of_one_le hr
    (one_le_mul_of_one_le_of_one_le hr hr))

theorem half_threshold {A D : ℝ} (ha : (1:ℝ)/2 ≤ A) (hd : 2 ≤ D) : 1/D ≤ A :=
  (one_div_le_one_div_of_le (by norm_num) hd).trans ha

variable (P₀ : Finset (Box H → V)) (g : H → V)

def firstList (R : ℝ) := P₀ ∪ pull (pairList P₀ R) (fun q => (q,(0:Trip H)))
def firstCost (R : ℝ) := R+pairCost R
def residualPrice (R : ℝ) := charge 2 (pairCost R)

theorem first_window (hp : Window S R n P₀) :
    Window S (firstCost R) (n*80) (firstList P₀ R) :=
  (hp.relax le_rfl (by omega : n ≤ n*80)).union
    ((pair_window _ hp).pull _ (by intro x y; simp [Prod.mk_add_mk]))

def affordable (S : Finset V) (n : ℕ) (g : H → V) (x : H) (z : V) :=
  z=0 ∨ ∃ t : Trip H, z-delta g (x,t) ∈ vocab S (n*320)

def hitSome (P Q : Finset (Box H → V)) (g : H → V) (D : ℝ) (x : H) (z : V) :=
  1/D ≤ pr (fun u => ready P g x u ∧ hits Q (x,u) (delta g (x,u)-z))

theorem fix_one (hp : Window S R n P₀) (hf : pr (fails P₀ g) ≤ 1/70000) (x : H) :
    ∃ z : V, (reliable P₀ g x → z=0) ∧ affordable S n g x z ∧
      hitSome P₀ (firstList P₀ R) g (residualPrice R) x z := by
  have h₀ := ready_at _ _ x hf
  have h₁ := pair_window _ hp
  have hr : 2 ≤ residualPrice R := price_ge (by norm_num) h₁.one
  by_cases he : reliable P₀ g x
  · refine ⟨0,fun _ => rfl,Or.inl rfl,?_⟩
    have hq : pr (fun u => ¬hits P₀ (x,u) (delta g (x,u))) ≤ 1/100 := he
    have ha := pr_replace h₀ hq
    apply le_trans (half_threshold (by linarith only [ha] :
      1/2 ≤ pr (fun u => ready P₀ g x u ∧ hits P₀ (x,u) (delta g (x,u)))) hr)
    apply pr_mono
    intro i hi
    rw [sub_zero]
    exact ⟨hi.1,hi.2.mono subset_union_left⟩
  obtain ⟨t,ht⟩ := pr_exists (lt_of_lt_of_le (by norm_num : (0:ℝ) < 99/100) h₀)
  let a : Pair H := (0,t)
  let L := fun u : Trip H => ((x,u),(0:Trip H))
  have hm : 1/2 ≤ pr (fun u => ready P₀ g x u ∧
      hits (pairList P₀ R) (a+L u) (delta g (x,u)-delta g (x,t))) := by
    apply ((show (1:ℝ)/2 ≤ 99/100 by norm_num).trans h₀).trans
    apply pr_mono
    intro u hu
    rw [show a+L u=((x,u),t) by simp [a,L,Prod.mk_add_mk]]
    exact ⟨hu,pair_hits _ _ hp _ _ _ hu ht⟩
  obtain ⟨p,hm',d,hd,hk⟩ := lock h₁ (by norm_num : (0:ℝ)<2)
    (ready P₀ g x) a L (fun u => delta g (x,u)-delta g (x,t)) hm
  refine ⟨delta g (x,t)+(p a-d),fun ha => (he ha).elim,Or.inr ⟨t,?_⟩,?_⟩
  · rw [add_sub_cancel_left]
    have h := voc_sub (h₁.voice _ hm' a) (h₁.errors_words hd)
    rwa [show n*80+(n*80+n*80+n*80)=n*320 by omega] at h
  · apply hk.trans
    apply pr_mono
    intro u hu
    refine ⟨hu.1,?_⟩
    rw [← sub_sub,hu.2,add_sub_cancel_left]
    have h := hits.pull (fun q => (q,(0:Trip H))) (x,u)
        (P:=pairList P₀ R) (v:=p (L u)) ⟨p,hm',rfl⟩
    exact h.mono subset_union_right

omit [Fintype H] in
theorem fixes_spoken {d : H → V} (hg : spoken S m g)
    (hd : ∀ x, affordable S n g x (d x)) : spoken S (m+(n*320+m*8)) (g-d) := by
  intro x
  have h : d x ∈ vocab S (n*320+m*8) := by
    rcases hd x with h0|⟨t,h⟩
    · rw [h0]; exact vocab_zero _ _
    · have ht := voc_add h (delta_spoken hg (x,t))
      rwa [sub_add_cancel] at ht
  exact voc_sub (hg x) h

def secondList (R : ℝ) :=
  peel (pairList P₀ R + pull (firstList P₀ R) rightCube) (residualPrice R)
    (pairCost R * firstCost R)

def secondCost (R : ℝ) := cutCost (residualPrice R) (pairCost R * firstCost R)

theorem second_window (hp : Window S R n P₀) :
    Window S (secondCost R) (n*800) (secondList P₀ R) := by
  have m₀ := pair_window _ hp
  have h := (m₀.add ((first_window _ hp).pull rightCube (fun _ _ => rfl))).peel
    (charge_one (by norm_num : (1:ℝ)≤2) m₀.one)
  apply Window.relax h le_rfl
  omega

theorem second_hits (hp : Window S R n P₀) (x : H) (t : Trip H) (z : V)
    (h : hitSome P₀ (firstList P₀ R) g (residualPrice R) x z)
    (ht : ready P₀ g x t) : hits (secondList P₀ R) (x,t) (delta g (x,t)-z) := by
  have h₀ := pair_window _ hp
  apply peel_hit (h₀.add ((first_window _ hp).pull rightCube (fun _ _ => rfl)))
    (charge_one (by norm_num : (1:ℝ)≤2) h₀.one)
  apply le_trans (show 1/charge 2 (pairCost R) ≤
    pr (fun u => ready P₀ g x u ∧ hits (firstList P₀ R) (x,u) (delta g (x,u)-z)) from h)
  apply pr_mono
  intro u hu
  have he := (pair_hits _ _ hp x t u ht hu.1).add (hits.pull rightCube ((x,t),u) hu.2)
  rw [show delta g (x,t)-delta g (x,u)+(delta g (x,u)-z) = delta g (x,t)-z by abel] at he
  exact he

end Cube
end Cyclic

end

/-! ## Completion -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

variable {S : Finset V} {P Q : Finset (H → V)} {m n : ℕ} {R T : ℝ}
variable {x : H} {v w : V}

variable (P₀ : Finset (Box H → V)) (g : H → V)

def surround (i : Idx) (q : Pair H) := piece i q.1 q.2
def completeList (R : ℝ) :=
  peel (alt fun i => pull (secondList P₀ R) (surround i)) 2 (secondCost R ^ 8)
def completeCost (R : ℝ) := cutCost 2 (secondCost R ^ 8)

theorem orbit_window (hp : Window S R n P₀) :
    Window S (secondCost R ^ 8) (n*800*8)
      (alt fun i => pull (secondList P₀ R) (surround i)) :=
  alt_window _ fun i => (second_window _ hp).pull _ fun _ _ => piece_add i _ _ _ _

theorem complete_window (hp : Window S R n P₀) :
    Window S (completeCost R) (n*32000) (completeList P₀ R) := by
  have h := (orbit_window _ hp).peel (by norm_num : (1:ℝ) ≤ 2)
  apply Window.relax h le_rfl
  omega

theorem all_ready (hf : pr (fails P₀ g) ≤ 1/70000) (q : Box H) :
    1/2 ≤ pr (fun v => ∀ i, ready P₀ g (vertex i q) (v-mask i q.2)) := by
  let A := fun (i : Idx) (v : Trip H) => ready P₀ g (vertex i q) (v-mask i q.2)
  have h (i : Idx) : pr (fun v => ¬A i v) ≤ 1/100 := by
    rw [pr_shift_sub (fun u => ¬ready P₀ g (vertex i q) u)]
    exact ready_prob _ _ _ hf
  have he := all_but h
  rw [pr_not,idx_size] at he
  change 1/2 ≤ pr (fun v => ∀ i, A i v)
  linarith only [he]

theorem complete_hits (hp : Window S R n P₀) (hf : pr (fails P₀ g) ≤ 1/70000)
    (d : H → V) (hd : ∀ x, hitSome P₀ (firstList P₀ R) g (residualPrice R) x (d x))
    (q : Box H) : hits (completeList P₀ R) q (delta (g-d) q) := by
  apply peel_hit (orbit_window _ hp) (by norm_num : (1:ℝ) ≤ 2)
  apply (all_ready _ _ hf q).trans
  apply pr_mono
  intro v hv
  let A := fun i => delta g (piece i q v)
  let B := fun i => d (vertex i q)
  rw [delta_sub,split_cube g q v]
  change hits _ _ (alt A - alt B)
  rw [← alt_sub]
  apply alt_hits
  intro i
  exact hits.pull (surround i) (q,v) (second_hits _ _ hp _ _ _ (hd _) (hv i))

theorem complete_cube (hp : Window S R n P₀) (hf : pr (fails P₀ g) ≤ 1/70000) :
    ∃ d : H → V, (∀ x, affordable S n g x (d x)) ∧
      pr (fun x => d x ≠ 0) ≤ 100*pr (fails P₀ g) ∧
      ∀ q, hits (completeList P₀ R) q (delta (g-d) q) := by
  choose d h0 hd he using fix_one _ _ hp hf
  refine ⟨d,hd,?_,complete_hits _ _ hp hf d he⟩
  exact (pr_mono (fun x h hh => h (h0 x hh))).trans (base_count _ _)

attribute [local irreducible] vocab completeList completeCost in
theorem fixed_completion (A : Finset V) (ε : ℝ) (he : ε ≤ 1/70000)
    (h : pr (fun q => delta g q ∉ A) ≤ ε) :
    ∃ f : H → V, pr (fun x => g x ≠ f x) ≤ 100*ε ∧
      (∀ q, delta f q ∈ vocab A 32000) := by
  let F := fixed (Box H) A
  have ha : 1 ≤ len A + 1 := le_add_of_nonneg_left (len_nonneg _)
  have hs : Window A (len A + 1) 1 F := fixed_small ha
    (le_add_of_nonneg_right zero_le_one) (fun _ hx => vocab_mem hx)
  have hh : pr (fails F g) ≤ ε :=
    (pr_mono (fun _ h₀ hx => h₀ (hits_fixed hx))).trans h
  obtain ⟨d,_,hd,he'⟩ := complete_cube _ _ hs (hh.trans he)
  have hc := complete_window _ hs
  have hvo (q : Box H) : delta (g-d) q ∈ vocab A 32000 := by
    obtain ⟨p,hp,heq⟩ := he' q
    rw [← heq]
    have hw := hc.voice p hp q
    rw [one_mul] at hw
    exact hw
  refine ⟨g-d,?_,hvo⟩
  apply le_trans _ (hd.trans (mul_le_mul_of_nonneg_left hh (by norm_num)))
  exact pr_mono fun x hx hz => hx (by simp [hz])

end Cube
end Cyclic

end

/-! ## Growth -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

def PolyRate (f : ℝ → ℝ) : Prop :=
  ∃ n : ℕ, ∀ K : ℝ, 2 ≤ K → 1 ≤ f K ∧ f K ≤ K^n

namespace PolyRate

variable {f g : ℝ → ℝ}

theorem one (hf : PolyRate f) {K : ℝ} (hK : 2 ≤ K) : 1 ≤ f K := by
  obtain ⟨n,h⟩ := hf
  exact (h K hK).1

theorem base : PolyRate (fun K => K) := by
  exact ⟨1,fun K h => ⟨by linarith,by simp⟩⟩

theorem const {c : ℝ} (hc : 1 ≤ c) : PolyRate (fun _ => c) := by
  obtain ⟨n,hn⟩ := exists_nat_gt c
  exact ⟨n,fun K h => ⟨hc,(show c ≤ 2^n by linarith [Law.two_power_bound n]).trans
    (pow_le_pow_left₀ (by norm_num) h n)⟩⟩

theorem add (hf : PolyRate f) (hg : PolyRate g) : PolyRate (fun K => f K + g K) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  refine ⟨n+m+1,?_⟩
  intro K h
  have hk : 1 ≤ K := by linarith
  obtain ⟨a,b⟩ := hn _ h
  obtain ⟨c,d⟩ := hm _ h
  refine ⟨by linarith,?_⟩
  have hu := b.trans (pow_le_pow_right₀ hk (Nat.le_add_right n m))
  have hv := d.trans (pow_le_pow_right₀ hk (Nat.le_add_left m n))
  rw [pow_succ]
  linarith only [hu,hv,mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ K^(n+m))]

theorem mul (hf : PolyRate f) (hg : PolyRate g) : PolyRate (fun K => f K * g K) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := hg
  refine ⟨n+m,?_⟩
  intro K h
  obtain ⟨a,b⟩ := hn _ h
  obtain ⟨c,d⟩ := hm _ h
  rw [pow_add]
  exact ⟨one_le_mul_of_one_le_of_one_le a c,mul_le_mul b d (by linarith) (by positivity)⟩

theorem pow (hf : PolyRate f) (r : ℕ) : PolyRate (fun K => f K ^ r) := by
  obtain ⟨n,hn⟩ := hf
  refine ⟨n*r,?_⟩
  intro K h
  obtain ⟨a,b⟩ := hn _ h
  rw [pow_mul]
  exact ⟨one_le_pow₀ a,pow_le_pow_left₀ (by linarith) b _⟩

theorem comp (hf : PolyRate f) (hg : PolyRate g) :
    PolyRate (fun K => f (2*g K)) := by
  obtain ⟨n,hn⟩ := hf
  obtain ⟨m,hm⟩ := ((const (by norm_num : 1 ≤ (2:ℝ))).mul hg).pow n
  refine ⟨m,?_⟩
  intro K h
  obtain ⟨a,b⟩ := hn (2*g K) (by linarith [hg.one h])
  exact ⟨a,b.trans (hm K h).2⟩

theorem defect (hf : PolyRate f) : PolyRate (fun K => limitD (f K)) := by
  unfold limitD
  repeat' first | apply PolyRate.pow | apply PolyRate.mul | apply PolyRate.add | exact hf |
    exact const (by norm_num)

theorem charge (hf : PolyRate f) (hg : PolyRate g) :
    PolyRate (fun K => Cube.charge (f K) (g K)) := hf.mul (hg.mul (hg.mul hg))

theorem cut (hf : PolyRate f) (hg : PolyRate g) :
    PolyRate (fun K => cutCost (f K) (g K)) :=
  (hg.mul (hg.mul hg)).mul (hg.mul (hf.charge hg))

theorem pair (hf : PolyRate f) : PolyRate (fun K => pairCost (f K)) :=
  (const (by norm_num : (1:ℝ) ≤ 2)).cut (((hf.mul hf).add (const le_rfl)).pow 8)

theorem second (hf : PolyRate f) : PolyRate (fun K => secondCost (f K)) :=
  ((const (by norm_num : (1:ℝ) ≤ 2)).charge hf.pair).cut (hf.pair.mul (hf.add hf.pair))

theorem complete (hf : PolyRate f) : PolyRate (fun K => completeCost (f K)) :=
  (const (by norm_num : (1:ℝ) ≤ 2)).cut (hf.second.pow 8)

end PolyRate

end Cube
end Cyclic

end

/-! ## FullCube -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

attribute [local irreducible] vocab completeList completeCost

def coverBase (K : ℝ) := 4*K^2
def lost (K : ℝ) := coverBase K ^ 8
def budget (K : ℝ) := 2000000 * lost K
def cost₀ (K : ℝ) := startCost (1/K) (1/budget K)
def cost₁ (K : ℝ) := completeCost (cost₀ K)
def loss₁ (K : ℝ) := 2*lost K

theorem poly_coverBase : PolyRate coverBase :=
  (PolyRate.const (by norm_num : (1:ℝ) ≤ 4)).mul (PolyRate.base.pow 2)

theorem poly_lost : PolyRate lost := poly_coverBase.pow 8
theorem poly_loss : PolyRate loss₁ :=
  (PolyRate.const (by norm_num : (1:ℝ) ≤ 2)).mul poly_lost

theorem poly_budget : PolyRate budget :=
  (PolyRate.const (by norm_num : (1:ℝ) ≤ 2000000)).mul poly_lost

theorem poly_links {f g h a : ℝ → ℝ} (hf : PolyRate f) (hg : PolyRate g) (hh : PolyRate h)
    (ha : PolyRate a) : PolyRate (fun K => linksCost (f K) (g K) (h K) (a K)) := by
  have d := hf.defect
  unfold linksCost
  repeat' first | exact hf | exact hg | exact hh | exact ha | exact d |
    apply PolyRate.pow | apply PolyRate.mul | apply PolyRate.add | exact PolyRate.const (by norm_num)

theorem inverse_lost (K : ℝ) : ((1/K)^2/4)^8 = 1/lost K := by
  rw [one_div_pow,div_div,one_div_pow,lost,coverBase,mul_comm (4:ℝ) _]

theorem poly_start : PolyRate cost₀ := by
  have hs {a : ℝ → ℝ} (ha : PolyRate a) :
      PolyRate (fun K => shiftCost (1/a K) (1/budget K)) := by
    simp only [shiftCost,one_div,div_inv_eq_mul,one_mul]
    exact (ha.mul poly_budget).add (PolyRate.const (by norm_num : (1:ℝ) ≤ 2))
  have hred (K : ℝ) : cost₀ K =
      linksCost ((8*K^2)^2) (shiftCost (1/lost K) (1/budget K))
        (shiftCost (1/(2*lost K)) (1/budget K))
        (shiftCost (1/(coverBase K*(16*lost K))) (1/budget K)) := by
    have h (a b : ℝ) : (1/a)/b = 1/(b*a) := by
      rw [div_div,mul_comm a b]
    dsimp only [cost₀,startCost]
    rw [inverse_lost,one_div_pow,h,h,h,h]
    simp only [coverBase,one_div,← inv_pow,← mul_inv,inv_inv]
  unfold cost₀ at hred
  rw [show cost₀ = _ from funext hred]
  apply poly_links _ (hs poly_lost) (hs poly_loss)
    (hs (poly_coverBase.mul ((PolyRate.const (by norm_num : (1:ℝ) ≤ 16)).mul poly_lost)))
  exact ((PolyRate.const (by norm_num : (1:ℝ) ≤ 8)).mul (PolyRate.base.pow 2)).pow 2

theorem poly_full : PolyRate cost₁ := poly_start.complete

theorem total_cube {S : Finset V} (A : H → Prop) (f : H → V) (hf : spoken S 1 f)
    (K : ℝ) (hk : 2 ≤ K) (hc : size H^4/K ≤ cubeCount A f) :
    ∃ (g : H → V) (P : Finset (Box H → V)),
      spoken S 30729 g ∧ Window S (cost₁ K) 3072000 P ∧
      1/loss₁ K ≤ pr (fun x => A x ∧ g x=f x) ∧ ∀ q, hits P q (delta g q) := by
  have hL := poly_lost.one hk
  have hb : 2000000 ≤ budget K := by unfold budget; linarith
  obtain ⟨u,P,hu,hp,h₀,h₁⟩ := initial_window A f hf (1/K) (1/budget K) (by positivity)
    ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
    (by rw [one_div,inv_mul_eq_div]; exact hc)
  rw [inverse_lost] at h₀
  have hf' : pr (fails P u) ≤ 17*(1/budget K) := h₁
  have h₂ : pr (fails P u) ≤ 1/70000 := by
    apply hf'.trans
    rw [← mul_div_assoc,mul_one]
    exact (div_le_div_iff₀ (by linarith) (by norm_num)).mpr (by linarith)
  obtain ⟨d,hd,hd',he⟩ := complete_cube _ _ hp h₂
  have hs := fixes_spoken _ hu hd
  have hw := complete_window _ hp
  refine ⟨u-d,_,hs,hw,?_,he⟩
  have hd₀ : pr (fun x => ¬d x=0) ≤ 100*(17*(1/budget K)) :=
    hd'.trans (mul_le_mul_of_nonneg_left hf' (by norm_num))
  have hi : 1/loss₁ K ≤ 1/lost K - 100*(17*(1/budget K)) := by
    unfold loss₁ budget
    have hl : 0 < lost K := by linarith
    field_simp
    norm_num
  apply (hi.trans (pr_replace h₀ hd₀)).trans
  apply pr_mono
  exact fun i he => ⟨he.1.1,by simp [he.2,he.1.2]⟩

end Cube
end Cyclic

end

/-! ## Normalize -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

variable {S : Finset V} {P Q : Finset (H → V)} {m n : ℕ} {R T : ℝ}
variable {x : H} {v w : V}

attribute [local irreducible] vocab

def atPt (P : Finset (H → V)) (x : H) := P.image (fun p => p x)
def normalized (P : Finset (H → V)) := ∀ p ∈ P, p 0 = 0
def centred (p : H → V) (x : H) := p x - p 0
def center (P : Finset (H → V)) := P.image centred

omit [Fintype H] [AddCommGroup H] [AddCommGroup V] in
theorem at_mem {p : H → V} (hp : p ∈ P) (i : H) : p i ∈ atPt P i := mem_image_of_mem _ hp

omit [Fintype H] [AddCommGroup H] [AddCommGroup V] in
theorem at_mono (h : P ⊆ Q) (x : H) : atPt P x ⊆ atPt Q x := image_mono (fun p => p x) h

omit [Fintype H] [AddCommGroup H] [AddCommGroup V] in
theorem at_len (P : Finset (H → V)) (x : H) : len (atPt P x) ≤ len P := len_image _ _

omit [Fintype H] [AddCommGroup H] in
theorem at_voice (hp : ∀ p ∈ P, spoken S n p) (x : H) : atPt P x ⊆ vocab S n := by
  intro y hy
  obtain ⟨p,ha,rfl⟩ := mem_image.mp hy
  exact hp _ ha _

theorem normalized.union (hp : normalized P) (hq : normalized Q) : normalized (P∪Q) :=
  fun _ h => (mem_union.mp h).elim (hp _) (hq _)

theorem normalized.sub (hp : normalized P) (hq : normalized Q) : normalized (P-Q) := by
  intro w h
  obtain ⟨p,ha,q,hb,rfl⟩ := mem_sub.mp h
  rw [Pi.sub_apply,hp p ha,hq q hb,sub_self]

theorem zero_normal : normalized (zeros H V) := by
  intro p hp
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
  exact mem_singleton.mp hz

theorem center_normal (P : Finset (H → V)) : normalized (center P) := by
  intro p hp
  obtain ⟨q,_,rfl⟩ := mem_image.mp hp
  exact sub_self _

theorem center_window (hp : Window S R n P) : Window S R (n+n) (center P) := by
  refine ⟨hp.one,(len_image _ _).trans hp.count,?_,?_⟩
  · intro q hq
    obtain ⟨p,ha,rfl⟩ := mem_image.mp hq
    have h : defects (centred p) ⊆ (defects p).image fun z => z-p 0 := by
      intro z hz
      obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hz
      refine mem_image.mpr ⟨_,defect_mem p x y,?_⟩
      simp only [defect,centred]
      abel
    exact ((len_mono h).trans (len_image _ _)).trans (hp.cost _ ha)
  · intro q hq
    obtain ⟨p,ha,rfl⟩ := mem_image.mp hq
    exact fun x => voc_sub (hp.voice p ha x) (hp.voice p ha 0)

theorem center_copy {p : H → V} (hp : p ∈ P) (x : H) :
    p x ∈ atPt (center P) x + atPt P 0 := by
  have h := add_mem_add (at_mem (mem_image_of_mem centred hp) x) (at_mem hp 0)
  simpa only [center,centred,sub_add_cancel] using h

theorem def_len_sub (p q : H → V) :
    len (defects (p-q)) ≤ len (defects p)*len (defects q) := by
  apply le_trans _ (len_sub _ _)
  apply len_mono
  intro w hw
  obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hw
  refine mem_sub.mpr ⟨_,defect_mem p a b,_,defect_mem q a b,?_⟩
  simp only [defect,Pi.sub_apply]
  abel

theorem def_len_add (p q : H → V) :
    len (defects (p+q)) ≤ len (defects p)*len (defects q) := by
  apply le_trans _ (len_add _ _)
  apply len_mono
  intro w hw
  obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hw
  refine mem_add.mpr ⟨_,defect_mem p a b,_,defect_mem q a b,?_⟩
  simp only [defect,Pi.add_apply]
  abel

end Cube
end Cyclic

end

/-! ## Separate -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

variable {S : Finset V} {P Q : Finset (H → V)} {m n : ℕ} {R T : ℝ}
variable {x : H} {v w : V}

attribute [local irreducible] vocab

variable {I : Type} [AddCommGroup I] [Fintype I]

omit [Fintype H] in
theorem normalized.pull (hp : normalized P) (a : I → H) (ha : a 0 = 0) :
    normalized (Cube.pull P a) := by
  intro q hq
  obtain ⟨p,h,rfl⟩ := mem_image.mp hq
  exact (congrArg p ha).trans (hp p h)

omit [Fintype H] [AddCommGroup H] [AddCommGroup I] [AddCommGroup V] in
theorem pulled {p : H → V} (hp : p ∈ P) (a : I → H) : p ∘ a ∈ pull P a :=
  mem_image_of_mem _ hp

def g₀ (x : H) : Box H := (x,0,0,0)
def g₁ (x : H) : Box H := (0,x,0,0)
def g₂ (x : H) : Box H := (0,0,x,0)
def g₃ (x : H) : Box H := (0,0,0,x)

variable (W : Finset (Box H → V))

def pieces :=
  (pull (center W) g₀ ∪ pull (center W) g₁) ∪ (pull (center W) g₂ ∪ pull (center W) g₃)
def fees := atPt W 0 - (errors (center W) + errors (center W) + errors (center W))

def parts (g : H → V) (F : Finset (H → V)) (D : Finset V) :=
  ∀ x a b c, delta g (x,a,b,c) ∈ D + atPt F x + atPt F a + atPt F b + atPt F c

theorem pieces_normal : normalized (pieces W) := by
  have h := center_normal W
  exact ((h.pull g₀ rfl).union (h.pull g₁ rfl)).union ((h.pull g₂ rfl).union (h.pull g₃ rfl))

theorem pieces_window (h : Window S R n W) : Window S (R+R+(R+R)) (n+n) (pieces W) := by
  have hh := center_window h
  exact ((hh.pull g₀ (by intro x y; simp [g₀,Prod.mk_add_mk])).union
    (hh.pull g₁ (by intro x y; simp [g₁,Prod.mk_add_mk]))).union
    ((hh.pull g₂ (by intro x y; simp [g₂,Prod.mk_add_mk])).union
    (hh.pull g₃ (by intro x y; simp [g₃,Prod.mk_add_mk])))

def feeCost (R : ℝ) := R * (R*R*(R*R)*(R*R))

theorem fees_bound (h : Window S R n W) : len (fees W) ≤ feeCost R := by
  have he := (center_window h).errors_bound
  have hr := h.pos
  have h' := (len_add _ _).trans (mul_self_le_mul_self (len_nonneg _) he)
  exact (len_sub _ _).trans (mul_le_mul ((at_len _ _).trans h.count)
    ((len_add _ _).trans (mul_le_mul h' he (len_nonneg _) (by positivity)))
    (len_nonneg _) hr.le)

theorem separate (g : H → V) (h : ∀ q, hits W q (delta g q)) :
    parts g (pieces W) (fees W) := by
  intro x a b c
  obtain ⟨p,hp,h₀⟩ := h (x,a,b,c)
  let u := centred p
  have hu : u ∈ center W := mem_image_of_mem _ hp
  have h₁ : u ∘ g₀ ∈ pieces W := mem_union_left _ (mem_union_left _ (pulled hu _))
  have h₂ : u ∘ g₁ ∈ pieces W := mem_union_left _ (mem_union_right _ (pulled hu _))
  have h₃ : u ∘ g₂ ∈ pieces W := mem_union_right _ (mem_union_left _ (pulled hu _))
  have h₄ : u ∘ g₃ ∈ pieces W := mem_union_right _ (mem_union_right _ (pulled hu _))
  have h₅ := add_mem_add (add_mem_add (in_errors hu (g₀ x) (g₁ a))
    (in_errors hu (g₂ b) (g₃ c))) (in_errors hu (g₀ x+g₁ a) (g₂ b+g₃ c))
  have hh := add_mem_add (add_mem_add (add_mem_add (add_mem_add (sub_mem_sub (at_mem hp 0) h₅)
    (at_mem h₁ x)) (at_mem h₂ a)) (at_mem h₃ b)) (at_mem h₄ c)
  rw [← h₀]
  unfold fees
  convert hh using 1
  simp only [defect,Function.comp_apply,u,centred,g₀,g₁,g₂,g₃,Prod.mk_add_mk,add_zero,zero_add]
  abel

omit [Fintype H] in
theorem parts_mono {g : H → V} {D D' : Finset V}
    (h : parts g P D) (ha : P ⊆ Q) (hd : D ⊆ D') : parts g Q D' := by
  intro x a b c
  exact add_subset_add (add_subset_add (add_subset_add
    (add_subset_add hd (at_mono ha _)) (at_mono ha _))
    (at_mono ha _)) (at_mono ha _) (h x a b c)

end Cube
end Cyclic

end

/-! ## RowsMixed -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

variable {S : Finset V} {P Q : Finset (H → V)} {m n : ℕ} {R T : ℝ}
variable {x : H} {v w : V}

def form (f : H → V) (P : Finset (H → V)) (C : Finset V) :=
  ∀ a b, ∃ c ∈ C, ∃ p ∈ P, ∃ q ∈ P, defect f a b = c+p a+q b

def feeRow (f : H → V) (P : Finset (H → V)) (D : Finset V) (h : H) :=
  ({deriv f h 0} : Finset V) + D + atPt P 0 + atPt P h

omit [Fintype H] in
theorem form_row {f : H → V} {D : Finset V} (h : parts f P D) (a : H) :
    form (deriv f a) P (feeRow f P D a) := by
  intro x y
  obtain ⟨z,hz,b,hb,e⟩ := mem_add.mp (h 0 a x y)
  obtain ⟨z',hz',c,hc,e'⟩ := mem_add.mp hz
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
  obtain ⟨z₀,h₀,l,h₁,rfl⟩ := mem_add.mp hz'
  obtain ⟨v,hv,w,hw,rfl⟩ := mem_add.mp h₀
  have h₂ := add_mem_add (add_mem_add (add_mem_add (mem_singleton_self (deriv f a 0)) hv) hw) h₁
  refine ⟨_,h₂,p,hp,q,hq,?_⟩
  rw [← e',delta_deriv] at e
  simp only [plane,zero_add] at e
  have hh : defect (deriv f a) x y = deriv f a 0 +
      (-(deriv f a 0 - deriv f a x - (deriv f a y - deriv f a (x+y)))) := by
    unfold defect
    abel
  rw [hh,← e]
  abel

omit [Fintype H] in
theorem fee_row_len (f : H → V) (P : Finset (H → V)) (D : Finset V) (h : H) :
    len (feeRow f P D h) ≤ len D * len P * len P := by
  have h₀ := len_add ({deriv f h 0} : Finset V) D
  rw [show len ({deriv f h 0} : Finset V) = 1 by simp [len],one_mul] at h₀
  apply le_trans (len_add _ _)
  apply mul_le_mul _ (at_len _ _) (len_nonneg _) (mul_nonneg (len_nonneg _) (len_nonneg _))
  exact (len_add _ _).trans (mul_le_mul h₀ (at_len _ _) (len_nonneg _) (len_nonneg _))

def pointBall (V : Type) [AddCommGroup V] : Balls V where
  near _ x := x=0
  zero _ := rfl
  inv h := by rw [h,neg_zero]
  mono _ h := h
  triangle ha hb := by rw [ha,hb,zero_add]

theorem split_energy (f U G : H → V) (D : ℝ) (hd : 0 < D)
    (hh : 1/D ≤ pr (fun z : H × H => f (z.1+z.2) = U z.1 + G z.2)) :
    size H^3/D^4 ≤ energy (fun _ => True) f := by
  let E := fun z : H × H => f z.1 = U (-z.2) + G (z.1+z.2)
  have hE : 1/D * size H^2 ≤ num E := by
    rw [le_pr,size_prod,← pow_two] at hh
    apply hh.trans
    apply num_inj (fun z => (z.1+z.2,-z.1))
    · intro z hz
      simp only [E,neg_neg,add_right_comm z.1 z.2 (-z.1),add_neg_cancel,zero_add]
      exact hz
    · rintro ⟨a,b⟩ ⟨c,d⟩ _ _ he
      simp only [Prod.mk.injEq,neg_inj] at he
      obtain ⟨h,rfl⟩ := he
      exact Prod.ext rfl (add_left_cancel h)
  have e := (pointBall V).mixed_count (fun _ => True) f (fun y => -U (-y)) (fun z => -G (-z))
    0 E (1/D) (by positivity) hE (by
      intro i j hij
      refine ⟨trivial,?_⟩
      change f i + -U (-j) + -G (-(0-i-j)) = 0
      change f i = U (-j) + G (i+j) at hij
      rw [hij,show -(0-i-j) = i+j by abel]
      abel)
  rw [one_div_pow,one_div,inv_mul_eq_div] at e
  exact e.trans (num_mono fun _ h => ⟨trivial,h.2.2.2.2.1,sub_eq_zero.mp h.2.2.2.2.2⟩)

theorem form_energy {f : H → V} {C : Finset V} (hf : form f P C)
    (hr : 0 < R) (hp : len P ≤ R) (hc : len C ≤ R) :
    size H^3 / (R*(R*R))^4 ≤ energy (fun _ => True) f := by
  let U := C ×ˢ (P ×ˢ P)
  let test := fun (z : V × (H → V) × (H → V)) (a : H × H) =>
    defect f a.1 a.2 = z.1 + z.2.1 a.1 + z.2.2 a.2
  have hu : len U ≤ R*(R*R) := by
    rw [len_prod,len_prod]
    exact mul_le_mul hc (mul_self_le_mul_self (len_nonneg _) hp)
      (mul_nonneg (len_nonneg _) (len_nonneg _)) hr.le
  have h : 1/1 ≤ pr (fun x => ∃ y ∈ U, test y x) := by
    rw [div_one,← pr_true (H × H)]
    apply pr_mono
    intro z _
    obtain ⟨c,hc,p,hp,q,hq,h⟩ := hf z.1 z.2
    exact ⟨(c,p,q),mem_product.mpr ⟨hc,mem_product.mpr ⟨hp,hq⟩⟩,h⟩
  obtain ⟨⟨c,p,q⟩,_,he⟩ := pr_claim U test (by positivity) hu (by norm_num) h
  rw [one_mul] at he
  apply split_energy f (fun a => f a - c - p a) (fun b => f b - q b) _ (by positivity)
  apply he.trans
  apply pr_mono
  intro z hz
  change f z.1+f z.2-f (z.1+z.2) = c+p z.1+q z.2 at hz
  rw [show f (z.1+z.2) = f z.1+f z.2-(c+p z.1+q z.2) by rw [← hz]; abel]
  abel

end Cube
end Cyclic

end

/-! ## RowExtend -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

variable {S : Finset V} {P Q : Finset (H → V)} {m n : ℕ} {R T : ℝ}
variable {x : H} {v w : V}

attribute [local irreducible] vocab

variable {C : Finset V} {f U : H → V} {b : V}

def rowTags (b : V) (U : H → V) (C : Finset V) (P : Finset (H → V)) :=
  ({b} : Finset V) - C + defects U - errors P

def tagCost (R T : ℝ) := R*T*(R*R)

theorem rowTags_bound (hp : Window S R n P) (hc : len C ≤ R) (hu : len (defects U) ≤ T)
    (b : V) : len (rowTags b U C P) ≤ tagCost R T := by
  have h := len_sub ({b} : Finset V) C
  rw [show len ({b} : Finset V)=1 by simp [len],one_mul] at h
  have ha := (len_add _ _).trans (mul_le_mul (h.trans hc) hu (len_nonneg _) hp.pos.le)
  have ht := (len_nonneg _).trans hu
  exact (len_sub _ _).trans (mul_le_mul ha hp.errors_bound (len_nonneg _) (mul_nonneg hp.pos.le ht))

def sumPair (P : Finset (H → V)) (C : Finset V) := P ×ˢ (P ×ˢ C)
def adjFn (r : H → V) (z : (H → V) × (H → V) × V) (y : H) := r y + z.1 y - z.2.1 y

theorem rowTags_good (hf : form f P C) (x y : H) (h : f (x-y)=U (x-y)+b) :
    ∃ z ∈ sumPair P (rowTags b U C P), adjFn (f-U) z y = (f-U) x + z.1 x - z.2.2 := by
  obtain ⟨c,hc,p,hp,q,hq,e⟩ := hf y (x-y)
  let t := b - c + defect U y (x-y) - defect q y (x-y)
  have ht : t ∈ rowTags b U C P := sub_mem_sub
    (add_mem_add (sub_mem_sub (mem_singleton_self b) hc) (defect_mem U y (x-y))) (in_errors hq _ _)
  refine ⟨(q,p,t),mem_product.mpr ⟨hq,mem_product.mpr ⟨hp,ht⟩⟩,?_⟩
  rw [defect,add_sub_cancel,h] at e
  have he : f x = f y+(U (x-y)+b)-(c+p y+q (x-y)) := by rw [← e]; abel
  simp only [adjFn,Pi.sub_apply,t,defect,add_sub_cancel,he]
  abel

def negList (P : Finset (H → V)) := zeros H V - P

def targets (U : H → V) (b : V) (C : Finset V) (P : Finset (H → V)) :=
  sumPair P (rowTags b U C P)

def targetCost (R T : ℝ) := R*(R*tagCost R T)

theorem targets_bound (hp : Window S R n P) (hc : len C ≤ R) (hu : len (defects U) ≤ T)
    (b : V) : len (targets U b C P) ≤ targetCost R T := by
  unfold targets sumPair
  rw [len_prod,len_prod]
  exact mul_le_mul hp.count
    (mul_le_mul hp.count (rowTags_bound hp hc hu b) (len_nonneg _) hp.pos.le)
    (mul_nonneg (len_nonneg _) (len_nonneg _)) hp.pos.le

def extras (f U : H → V) (b : V) (C : Finset V) (P : Finset (H → V)) (D : ℝ) :=
  (targets U b C P).biUnion fun z => (often D (adjFn (f-U) z)).image (fun v => v+z.2.2)

def outputCost (R T D : ℝ) := targetCost R T * (D*targetCost R T)

omit [AddCommGroup H] in
theorem negList_witness {p : H → V} (hp : p ∈ P) (x : H) : -p x ∈ atPt (negList P) x := by
  obtain ⟨g,hg,e⟩ := zero_hit (V:=V) x
  have h := at_mem (sub_mem_sub hg hp) x
  rw [Pi.sub_apply,e,zero_sub] at h
  exact h

theorem extend_row {D : ℝ} (hp : Window S R n P) (hf : form f P C) (hc : len C ≤ R)
    (hu : len (defects U) ≤ T) (ht : 0 < T) (hd : 0 < D)
    (h : 1/D ≤ pr (fun i => f i = U i+b)) :
    ∃ Z : Finset V, len Z ≤ outputCost R T D ∧
      ∀ x, f x - U x ∈ atPt (negList P) x + Z := by
  let W := targetCost R T
  let L := targets U b C P
  have hr := hp.pos
  have hw : 0 < W := by unfold W targetCost tagCost; positivity
  have hW : len L ≤ W := targets_bound hp hc hu b
  refine ⟨extras f U b C P (D*W),?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_right hW (by positivity : 0 ≤ D*W))
    exact len_biUnion _ _ (fun z _ => (len_image _ _).trans (len_often _ (by positivity)))
  intro x
  let F := fun z y => adjFn (f-U) z y = (f-U) x + z.1 x - z.2.2
  have hl : 1/D ≤ pr (fun y => ∃ z ∈ L, F z y) := by
    have h0 := h.trans_eq (pr_sub (fun i => f i=U i+b) x).symm
    exact h0.trans (pr_mono fun y hh => rowTags_good hf x y hh)
  obtain ⟨z,hz,hp'⟩ := pr_claim L F hw hW hd hl
  have ht' : (f-U) x + z.1 x - z.2.2 ∈ often (D*W) (adjFn (f-U) z) :=
    in_often (mul_pos hd hw) hp'
  have he : (f-U) x + z.1 x - z.2.2 + z.2.2 ∈ extras f U b C P (D*W) :=
    mem_biUnion.mpr ⟨z,hz,mem_image_of_mem (fun y => y+z.2.2) ht'⟩
  have hh := add_mem_add (negList_witness (mem_product.mp hz).1 x) he
  rw [sub_add_cancel,show -z.1 x + ((f-U) x + z.1 x) = (f-U) x by abel,Pi.sub_apply] at hh
  exact hh

end Cube
end Cyclic

end

/-! ## RowResult -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

variable {S : Finset V} {P Q : Finset (H → V)} {m n : ℕ} {R T : ℝ}
variable {x : H} {v w : V}

attribute [local irreducible] vocab

def modelCost (R : ℝ) := (R*(R*R))^4
def rowCost (R : ℝ) := limitD (modelCost R)
def constantCost (R : ℝ) := outputCost R (rowCost R) (8*modelCost R)
def rowsCost (R : ℝ) := R + rowCost R + constantCost R

theorem poly_rows {r : ℝ → ℝ} (hr : PolyRate r) : PolyRate (fun K => rowsCost (r K)) := by
  have h : PolyRate (fun K => modelCost (r K)) := (hr.mul (hr.mul hr)).pow 4
  have hu : PolyRate (fun K => rowCost (r K)) := h.defect
  have ht := (hr.mul hu).mul (hr.mul hr)
  have hw := hr.mul (hr.mul ht)
  have hd := (PolyRate.const (by norm_num : (1:ℝ) ≤ 8)).mul h
  exact (hr.add hu).add (hw.mul (hd.mul hw))

theorem neg_window (hp : Window S R n P) : Window S R n (negList P) := by
  have h := (zero_window S 0 (H:=H)).sub hp
  rw [one_mul,zero_add] at h
  exact h

def rowEquation (f U : H → V) (P : Finset (H → V)) (C : Finset V) :=
  ∀ x, f x - U x ∈ atPt P x + C

theorem limitD_one {J : ℝ} (h : 1 ≤ J) : 1 ≤ limitD J := by
  apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
  exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ h)) (by linarith))

theorem modelCost_one (h : 1 ≤ R) : 1 ≤ modelCost R :=
  one_le_pow₀ (one_le_mul_of_one_le_of_one_le h (one_le_mul_of_one_le_of_one_le h h))

theorem row_bounds (h : 1 ≤ R) :
    R ≤ rowsCost R ∧ rowCost R ≤ rowsCost R ∧ constantCost R ≤ rowsCost R := by
  have ha : 0 < modelCost R := zero_lt_one.trans_le (modelCost_one h)
  have hb : 0 < rowCost R := zero_lt_one.trans_le (limitD_one (modelCost_one h))
  have hc : 0 < constantCost R := by unfold constantCost outputCost targetCost tagCost; positivity
  unfold rowsCost
  constructor
  · linarith
  constructor <;> linarith

theorem row_model {f : H → V} {C : Finset V} (hp : Window S R n P) (hf : form f P C)
    (hc : len C ≤ R) (hm : spoken S m f) :
    ∃ (U : H → V) (Z : Finset V),
      U 0=0 ∧ len (defects U) ≤ rowsCost R ∧ spoken S (m+m) U ∧
      len Z ≤ rowsCost R ∧ rowEquation f U (negList P) Z := by
  have h₁ := form_energy hf hp.pos hp.count hc
  have hr := modelCost_one hp.one
  have ht : 0 < modelCost R := zero_lt_one.trans_le hr
  obtain ⟨⟨U,b⟩,hu,ha⟩ := graph_model _ _ (modelCost R) ht h₁
  have ha' : 1/(8*modelCost R) ≤ pr (fun i => f i=U i+b) := by
    rw [le_pr,one_div,inv_mul_eq_div]
    simpa only [true_and] using ha
  have h₂ : len (defects U) ≤ rowCost R := hu.2.1
  obtain ⟨Z,hZ,he⟩ := extend_row hp hf hc h₂
    (zero_lt_one.trans_le (limitD_one hr)) (by positivity) ha'
  have h₃ := row_bounds hp.one
  exact ⟨U,Z,hu.1,h₂.trans h₃.2.1,(graph_voice hu hm).1,hZ.trans h₃.2.2,he⟩

structure RowSystem (g : H → V) (B : H → H → V) (P : Finset (H → V))
    (C : H → Finset V) (R : ℝ) : Prop where
  at_zero : ∀ h, B h 0 = 0
  costs : ∀ h, len (defects (B h)) ≤ R
  fees : ∀ h, len (C h) ≤ R
  rows : ∀ h, rowEquation (deriv g h) (B h) P (C h)

theorem all_rows {g : H → V} {D : Finset V}
    (hp : Window S R n P) (hd : ∀ h, len (feeRow g P D h) ≤ R)
    (he : parts g P D) (hg : spoken S m g) :
    ∃ (B : H → H → V) (C : H → Finset V),
      RowSystem g B (negList P) C (rowsCost R) ∧
      (∀ h, spoken S (m+m+(m+m)) (B h)) ∧ Window S (rowsCost R) n (negList P) := by
  have hs (h : H) : spoken S (m+m) (deriv g h) := by
    intro x
    exact voc_sub (hg (x+h)) (hg x)
  choose B C h₀ h₁ h₂ h₃ h₄ using fun h => row_model hp (form_row he h) (hd h) (hs h)
  exact ⟨B,C,⟨h₀,h₁,h₃,h₄⟩,h₂,(neg_window hp).relax (row_bounds hp.one).1 le_rfl⟩

end Cube
end Cyclic

end

/-! ## Popular -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {ω α β : Type}
 [Fintype ω] [Fintype α] [Fintype β]

variable {S : Finset V} {P Q : Finset (H → V)} {m n : ℕ} {R T : ℝ}
variable {x : H} {v w : V}

theorem atom_bound (f : H → V) (c : V) :
    len (values f) * pr (fun x => f x=c) ≤ len (defects f) := by
  let E := univ.filter (fun x => f x=c)
  have hr (v : V) : ∃ x, v ∈ values f → f x=v := by
    by_cases h : v ∈ values f
    · obtain ⟨x,_,he⟩ := mem_image.mp h
      exact ⟨x,fun _ => he⟩
    exact ⟨0,fun a => (h a).elim⟩
  choose r hr using hr
  let σ := fun i : V × H => (r i.1+i.2,defect f (r i.1) i.2)
  have hm : Set.MapsTo σ (↑(values f ×ˢ E)) (↑((univ : Finset H) ×ˢ defects f)) := by
    intro z _
    exact mem_product.mpr ⟨mem_univ _,defect_mem f (r z.1) z.2⟩
  have hi : Set.InjOn σ (↑(values f ×ˢ E)) := by
    rintro ⟨u,x⟩ h ⟨w,y⟩ h' he
    obtain ⟨hu,hx⟩ := mem_product.mp h
    obtain ⟨hw,hy⟩ := mem_product.mp h'
    have h₁ : f x = c := (mem_filter.mp hx).2
    have h₂ : f y = c := (mem_filter.mp hy).2
    change (r u+x,defect f (r u) x) = (r w+y,defect f (r w) y) at he
    obtain ⟨ha,hb⟩ := Prod.mk.inj he
    rw [defect,defect,ha,hr _ hu,hr _ hw,h₁,h₂] at hb
    have e : u=w := add_right_cancel (sub_left_inj.mp hb)
    subst w
    exact Prod.ext rfl (add_left_cancel ha)
  have hb : len (values f ×ˢ E) ≤ len ((univ : Finset H) ×ˢ defects f) :=
    Nat.cast_le.mpr (card_le_card_of_injOn σ hm hi)
  rw [len_prod,len_prod,show len (univ : Finset H) = size H by simp [len,size]] at hb
  rw [pr_num,← mul_div_assoc,div_le_iff₀ (size_pos H),mul_comm (len (defects f))]
  exact hb

theorem atom_size (f : H → V) {c : V} {D : ℝ} (hd : 0 < D)
    (h : 1/D ≤ pr (fun x => f x=c)) :
    len (values f) ≤ len (defects f)*D := by
  have e := (mul_le_mul_of_nonneg_left h (len_nonneg (values f))).trans (atom_bound f c)
  rw [← mul_div_assoc,mul_one,div_le_iff₀ hd] at e
  exact e

theorem single_model {f : H → V} {A : Finset V} {K : ℝ}
    (hp : Window S R n P) (hf : len (defects f) ≤ T)
    (hk : 0 < K) (ha : len A ≤ K)
    (h : ∀ i, f i ∈ atPt P i + A) :
    ∃ p ∈ P, len (values (f-p)) ≤ (T*R)*(R*K) := by
  let F := fun (z : (H → V) × V) i => (f-z.1) i = z.2
  have ht : len (P ×ˢ A) ≤ R*K := by
    rw [len_prod]
    exact mul_le_mul hp.count ha (len_nonneg _) hp.pos.le
  have he : 1/1 ≤ pr (fun i => ∃ z ∈ P ×ˢ A, F z i) := by
    rw [div_one,← pr_true H]
    apply pr_mono
    intro i _
    obtain ⟨w,hw,t,ht,e⟩ := mem_add.mp (h i)
    obtain ⟨p,ha,rfl⟩ := mem_image.mp hw
    exact ⟨(p,t),mem_product.mpr ⟨ha,ht⟩,by
      change f i-p i=t
      rw [← e,add_sub_cancel_left]⟩
  obtain ⟨⟨p,t⟩,hm,hh⟩ := pr_claim _ F (mul_pos hp.pos hk) ht (by norm_num) he
  rw [one_mul] at hh
  have hv := (mem_product.mp hm).1
  refine ⟨p,hv,?_⟩
  apply (atom_size (f-p) (c:=t) (mul_pos hp.pos hk) hh).trans
  apply mul_le_mul_of_nonneg_right _ (mul_pos hp.pos hk).le
  exact (def_len_sub _ _).trans
    (mul_le_mul hf (hp.cost p hv) (len_nonneg _) ((len_nonneg _).trans hf))

end Cube
end Cyclic

end

/-! ## H6Compatibility -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
namespace H6
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {S : Finset V} {P Q : Finset (H → V)} {m n : ℕ} {R T : ℝ}
variable {g : H → V} {B : H → H → V} {C : H → Finset V}

attribute [local irreducible] vocab

theorem sum_bound {A D : Finset V} (ha : len A ≤ R) (hd : len D ≤ T) :
    len (A+D) ≤ R*T :=
  (len_add _ _).trans (mul_le_mul ha hd (len_nonneg _) ((len_nonneg _).trans ha))

theorem diff_bound {A D : Finset V} (ha : len A ≤ R) (hd : len D ≤ T) :
    len (A-D) ≤ R*T :=
  (len_sub _ _).trans (mul_le_mul ha hd (len_nonneg _) ((len_nonneg _).trans ha))

def offsets (B : H → H → V) (C : H → Finset V) (P : Finset (H → V)) (a b : H) :=
  C (a+b) - C a - C b + (defects (B a) - {B a b}) + (errors P - atPt P b)

def tripleCost (R : ℝ) := R * R * R
def offsetCost (R : ℝ) := tripleCost R * (R * 1) * tripleCost R
def pairCost (R : ℝ) := (tripleCost R * tripleCost R) * (tripleCost R * offsetCost R)

theorem offsets_bound (h : RowSystem g B P C R) (hp : Window S R n P) (a b : H) :
    len (offsets B C P a b) ≤ offsetCost R := by
  have hs : len ({B a b} : Finset V) ≤ 1 := by simp [len]
  exact sum_bound (sum_bound (diff_bound (diff_bound (h.fees _) (h.fees _)) (h.fees _))
    (diff_bound (h.costs _) hs)) (diff_bound hp.errors_bound ((at_len _ _).trans hp.count))

omit [Fintype H] in
theorem row_identity (g : H → V) (B : H → H → V) (a b x : H) :
    (B a + B b - B (a+b)) x =
      (deriv g (a+b) x - B (a+b) x) - (deriv g a (x+b) - B a (x+b)) -
      (deriv g b x - B b x) + (defect (B a) x b - B a b) := by
  simp only [Pi.sub_apply,Pi.add_apply,deriv,defect,show x+(a+b) = x+b+a by abel]
  abel

omit [Fintype H] [AddCommGroup H] in
theorem row_choice {f U : H → V} {D : Finset V} (h : rowEquation f U P D) (x : H) :
    ∃ p ∈ P, ∃ c ∈ D, f x - U x = p x + c := by
  obtain ⟨v,hv,c,hc,e⟩ := mem_add.mp (h x)
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
  exact ⟨p,hp,c,hc,e.symm⟩

theorem row_membership (h : RowSystem g B P C R) (a b x : H) :
    (B a + B b - B (a+b)) x ∈ atPt (P-P-P) x + offsets B C P a b := by
  obtain ⟨u,hu,i,hi,ei⟩ := row_choice (h.rows (a+b)) x
  obtain ⟨v,hv,j,hj,ej⟩ := row_choice (h.rows a) (x+b)
  obtain ⟨w,hw,k,hk,ek⟩ := row_choice (h.rows b) x
  have hp := at_mem (sub_mem_sub (sub_mem_sub hu hv) hw) x
  have ht := add_mem_add (add_mem_add (sub_mem_sub (sub_mem_sub hi hj) hk)
    (sub_mem_sub (defect_mem (B a) x b) (mem_singleton_self (B a b))))
    (sub_mem_sub (in_errors hv x b) (at_mem hv b))
  rw [row_identity g B a b x,ei,ej,ek]
  refine mem_add.mpr ⟨_,hp,_,ht,?_⟩
  simp only [Pi.sub_apply,defect]
  abel

theorem compatible (h : RowSystem g B P C R) (hp : Window S R n P) (a b : H) :
    ∃ p ∈ P-P-P, len (values (B a + B b - B (a+b) - p)) ≤ pairCost R := by
  have hr := hp.pos
  have hk : 0 < offsetCost R := by unfold offsetCost tripleCost; positivity
  have ha := (def_len_add _ _).trans (mul_le_mul (h.costs a) (h.costs b) (len_nonneg _) hr.le)
  have hd : len (defects (B a + B b - B (a+b))) ≤ tripleCost R :=
    (def_len_sub _ _).trans (mul_le_mul ha (h.costs _) (len_nonneg _) (mul_nonneg hr.le hr.le))
  exact single_model ((hp.sub hp).sub hp) hd hk (offsets_bound h hp a b) (row_membership h a b)

theorem poly_triple {r : ℝ → ℝ} (h : PolyRate r) :
    PolyRate (fun K => tripleCost (r K)) := (h.mul h).mul h

theorem poly_pair {r : ℝ → ℝ} (h : PolyRate r) :
    PolyRate (fun K => pairCost (r K)) := by
  have t := poly_triple h
  have u := (t.mul (h.mul (PolyRate.const le_rfl))).mul t
  exact (t.mul t).mul (t.mul u)

end H6
end Cube
end Cyclic

end

/-! ## H6Hierarchy -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic
namespace Cube
namespace H6
open Counting
set_option autoImplicit false

variable {V H : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H]
variable {S : Finset V} {P Q : Finset (H → V)} {m n : ℕ} {R T : ℝ}
variable {g : H → V} {B : H → H → V} {C : H → Finset V}

attribute [local irreducible] vocab

def piecesCost (R : ℝ) := R + R + (R + R)
def inputCost (R : ℝ) := piecesCost R + feeCost R * piecesCost R * piecesCost R
def rowRate (R : ℝ) := rowsCost (inputCost R)
def familyRate (R : ℝ) := piecesCost R + rowRate R + tripleCost (rowRate R)
def constantsRate (R : ℝ) := feeCost R + familyRate R * familyRate R

theorem common_bound {r s t u v : ℝ → ℝ} (hr : PolyRate r) (hs : PolyRate s)
    (ht : PolyRate t) (hu : PolyRate u) (hv : PolyRate v) (N : ℕ) :
    ∃ C : ℕ, N ≤ C ∧ ∀ K : ℝ, 2 ≤ K → r K ≤ K^C ∧ s K ≤ K^C ∧
      t K ≤ K^C ∧ u K ≤ K^C ∧ v K ≤ K^C := by
  obtain ⟨j,hj⟩ := (((hr.add hs).add ht).add hu).add hv
  refine ⟨N+j,Nat.le_add_right _ _,?_⟩
  intro K hk
  have h := (hj K hk).2.trans (pow_le_pow_right₀ (by linarith : 1 ≤ K) (Nat.le_add_left j N))
  have a := hr.one hk
  have b := hs.one hk
  have c := ht.one hk
  have d := hu.one hk
  have e := hv.one hk
  exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩

theorem uniform_bound (N : ℕ) :
    ∃ C : ℕ, N ≤ C ∧ ∀ K : ℝ, 2 ≤ K → loss₁ K ≤ K^C ∧ rowRate (cost₁ K) ≤ K^C ∧
      familyRate (cost₁ K) ≤ K^C ∧ constantsRate (cost₁ K) ≤ K^C ∧
      pairCost (rowRate (cost₁ K)) ≤ K^C := by
  have h := poly_full
  have d := h.mul h
  have f : PolyRate (fun K => feeCost (cost₁ K)) := h.mul ((d.mul d).mul d)
  have p : PolyRate (fun K => piecesCost (cost₁ K)) := (h.add h).add (h.add h)
  have i : PolyRate (fun K => inputCost (cost₁ K)) := p.add ((f.mul p).mul p)
  have r : PolyRate (fun K => rowRate (cost₁ K)) := poly_rows i
  have q : PolyRate (fun K => familyRate (cost₁ K)) := (p.add r).add (poly_triple r)
  exact common_bound poly_loss r q (f.add (q.mul q)) (poly_pair r) N

variable {W : Finset (Box H → V)}

theorem fees_words (h : Window S R n W) : fees W ⊆ vocab S (n*19) := by
  have he := (center_window h).errors_words
  intro z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hz
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hb
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_add.mp hu
  have h₀ := voc_sub (at_voice h.voice 0 ha) (voc_add (voc_add (he hi) (he hj)) (he hv))
  exact voc_le (by omega) h₀

theorem rows_from_cube (h : Window S R n W) (hg : spoken S m g)
    (hδ : ∀ q, hits W q (delta g q)) :
    ∃ (B : H → H → V) (C : H → Finset V),
      RowSystem g B (negList (pieces W)) C (rowRate R) ∧
      (∀ a, spoken S (m+m+(m+m)) (B a)) ∧
      Window S (rowRate R) (n+n) (negList (pieces W)) := by
  have hp : Window S (piecesCost R) (n+n) (pieces W) := pieces_window W h
  have hd := fees_bound W h
  have hr := hp.pos.le
  have hf := (len_nonneg _).trans hd
  have h₁ : piecesCost R ≤ inputCost R :=
    le_add_of_nonneg_right (mul_nonneg (mul_nonneg hf hr) hr)
  have h₂ (a : H) : len (feeRow g (pieces W) (fees W) a) ≤ inputCost R := by
    apply (fee_row_len _ _ _ _).trans
    apply le_trans _ (le_add_of_nonneg_left hr)
    exact mul_le_mul (mul_le_mul hd hp.count (len_nonneg _) hf)
      hp.count (len_nonneg _) (mul_nonneg hf hr)
  exact all_rows (hp.relax h₁ le_rfl) h₂ (separate W g hδ) hg

theorem union_window (hp : Window S R n P) (hq : Window S T n Q) :
    Window S (R+T+tripleCost T) (n+n+n) (P ∪ Q ∪ (Q-Q-Q)) :=
  ((hp.union hq).relax le_rfl (by omega : n ≤ n+n+n)).union ((hq.sub hq).sub hq)

attribute [local irreducible] cost₁ completeCost loss₁ rowRate

theorem hierarchy :
    ∃ C : ℕ, ∀ (H V : Type) [AddCommGroup H] [AddCommGroup V] [Fintype H]
      (A : H → Prop) (f : H → V) (K : ℝ), 2 ≤ K → size H^4/K ≤ cubeCount A f →
      ∃ (g : H → V) (B : H → H → V) (P : Finset (H → V)) (D : Finset V) (T : H → Finset V),
        size H/K^C ≤ num (fun x => A x ∧ g x = f x) ∧
        len P ≤ K^C ∧ len D ≤ K^C ∧ (∀ h, len (T h) ≤ K^C) ∧
        normalized P ∧ errors P ⊆ D ∧
        spoken (values f) C g ∧ (∀ p ∈ P, spoken (values f) C p) ∧
        (∀ h, spoken (values f) C (B h)) ∧ D ⊆ vocab (values f) C ∧
        (∀ h, B h 0 = 0) ∧ (∀ h, len (defects (B h)) ≤ K^C) ∧
        parts g P D ∧ (∀ h, rowEquation (deriv g h) (B h) P (T h)) ∧
        ∀ a b, ∃ p ∈ P, len (values (B a + B b - B (a+b) - p)) ≤ K^C := by
  obtain ⟨C,hC,hbound⟩ := uniform_bound (3072000*19)
  refine ⟨C,?_⟩
  intro H V _ _ _ A f K hk hc
  obtain ⟨hl,hr,hp,hd,ht⟩ := hbound K hk
  have hf : spoken (values f) 1 f := fun x => vocab_mem (value_mem f x)
  obtain ⟨g,W,hg,hw,ha,hδ⟩ := total_cube A f hf K hk hc
  have hag := (one_div_le_one_div_of_le (zero_lt_one.trans_le (poly_loss.one hk)) hl).trans ha
  rw [le_pr,one_div,inv_mul_eq_div] at hag
  obtain ⟨B,T,hs,hb,hq⟩ := rows_from_cube hw hg hδ
  let Q := negList (pieces W)
  let P := pieces W ∪ Q ∪ (Q-Q-Q)
  let D := fees W ∪ errors P
  have h₁ : pieces W ⊆ P := fun _ h => mem_union_left _ (mem_union_left _ h)
  have h₂ : Q ⊆ P := fun _ h => mem_union_left _ (mem_union_right _ h)
  have h₃ : Q-Q-Q ⊆ P := fun _ h => mem_union_right _ h
  have hn : normalized Q := zero_normal.sub (pieces_normal W)
  have hnorm : normalized P := ((pieces_normal W).union hn).union ((hn.sub hn).sub hn)
  have hP : Window (values f) (familyRate (cost₁ K)) 18432000 P :=
    union_window (pieces_window W hw) hq
  have hD : len D ≤ constantsRate (cost₁ K) :=
    (len_union _ _).trans (add_le_add (fees_bound W hw) hP.errors_bound)
  refine ⟨g,B,P,D,T,hag,hP.count.trans hp,hD.trans hd,fun h => (hs.fees h).trans hr,
    hnorm,fun _ h => mem_union_right _ h,?_,?_,?_,?_,hs.at_zero,
    fun h => (hs.costs h).trans hr,?_,?_,?_⟩
  · exact fun x => voc_le (le_trans (by decide) hC) (hg x)
  · exact fun p h x => voc_le (le_trans (by decide) hC) (hP.voice p h x)
  · exact fun h x => voc_le (le_trans (by decide) hC) (hb h x)
  · intro z hz
    rcases mem_union.mp hz with h | h
    · exact voc_le hC (fees_words hw h)
    · exact voc_le (le_trans (by decide) hC) (hP.errors_words h)
  · exact parts_mono (separate W g hδ) h₁ (fun _ h => mem_union_left _ h)
  · intro h x
    exact add_subset_add (at_mono h₂ x) (fun _ hy => hy) (hs.rows h x)
  · intro a b
    obtain ⟨p,h,hv⟩ := compatible hs hq a b
    exact ⟨p,h₃ h,hv.trans ht⟩

end H6
end Cube
end Cyclic

end

#print axioms Cyclic.Cube.total_cube
#print axioms Cyclic.Cube.fixed_completion
#print axioms Cyclic.Cube.form_energy
#print axioms Cyclic.Cube.extend_row
#print axioms Cyclic.Cube.H6.hierarchy
