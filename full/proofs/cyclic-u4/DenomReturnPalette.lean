import DenomReturnSlice
import DenomExactMixed

/-! Freeze whole functions, including their additive defect bounds.
All functions here are defined on the auxiliary group or its cube group. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Return
open Counting Cube Exact Partners
open Partners.Strip (H J ρ Z)
set_option autoImplicit false

variable {p j n m l d e k a b c : ℕ}


variable {G U : Type} [AddCommGroup G] [Fintype G] [AddCommGroup U] [Fintype U]

def Family (l : ℕ) (F : Finset (G → ℝ)) :=
  len F ≤ 2^l ∧ ∀ f ∈ F, len (defects f) ≤ 2^l

def Frame (l : ℕ) (f : G → ℝ) :=
  ∃ F : Finset (G → ℝ), Family l F ∧ ∀ x, hits F x (f x)

variable {F R : Finset (G → ℝ)} {f g : G → ℝ}

theorem Family.add (h : Family a F) (h' : Family b R) : Family (a+b) (F+R) := by
  rw [Family,pow_add]
  refine ⟨(len_add F R).trans (mul_le_mul h.1 h'.1 (len_nonneg _) (by positivity)),?_⟩
  intro w hw
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hw
  exact (def_len_add u v).trans (mul_le_mul (h.2 _ hu) (h'.2 _ hv) (len_nonneg _) (by positivity))

theorem Family.sub (h : Family a F) (h' : Family b R) : Family (a+b) (F-R) := by
  rw [Family,pow_add]
  refine ⟨(len_sub F R).trans (mul_le_mul h.1 h'.1 (len_nonneg _) (by positivity)),?_⟩
  intro w hw
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hw
  exact (def_len_sub u v).trans (mul_le_mul (h.2 _ hu) (h'.2 _ hv) (len_nonneg _) (by positivity))

theorem Family.pull (h : Family a F) (φ : U → G) (ha : ∀ x y, φ (x+y) = φ x + φ y) :
    Family a (pull F φ) := by
  refine ⟨(len_image _ _).trans h.1,?_⟩
  intro w hw
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
  apply le_trans _ (h.2 u hu)
  apply len_mono
  intro v hv
  obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hv
  simpa only [defect,Function.comp_apply,ha] using defect_mem u (φ x) (φ y)

theorem Family.fixed {D : Finset ℝ} (hd : len D ≤ 2^a) : Family a (fixed G D) := by
  refine ⟨(len_image _ _).trans hd,?_⟩
  intro w hw
  obtain ⟨x,_,rfl⟩ := mem_image.mp hw
  have he : defects (fun _ : G => x) ⊆ {x} := by
    intro v hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp hv
    simp [defect]
  exact (len_mono he).trans (by simpa [len] using one_le_pow₀ (n := a) (by norm_num : (1:ℝ) ≤ 2))

theorem Frame.mono (h : Frame a f) (hab : a ≤ b) : Frame b f := by
  obtain ⟨F,⟨hl,hd⟩,hh⟩ := h
  have h' := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hab
  exact ⟨F,⟨hl.trans h',fun x hx => (hd x hx).trans h'⟩,hh⟩

theorem Frame.add (h : Frame a f) (h' : Frame b g) : Frame (a+b) (fun x => f x+g x) := by
  obtain ⟨L,hl,hf⟩ := h
  obtain ⟨R,hr,hg⟩ := h'
  exact ⟨L+R,hl.add hr,fun x => (hf x).add (hg x)⟩

theorem Frame.sub (h : Frame a f) (h' : Frame b g) : Frame (a+b) (fun x => f x-g x) := by
  obtain ⟨L,hl,hf⟩ := h
  obtain ⟨R,hr,hg⟩ := h'
  exact ⟨L-R,hl.sub hr,fun x => (hf x).sub (hg x)⟩

theorem Frame.pull (h : Frame a f) (φ : U → G) (ha : ∀ x y, φ (x+y) = φ x + φ y) :
    Frame a (fun x => f (φ x)) := by
  obtain ⟨L,hl,hf⟩ := h
  exact ⟨_,hl.pull φ ha,fun x => hits.pull φ x (hf _)⟩

theorem Frame.freeze {A : G → Prop} (h : Frame b f) (ha : 1/2^a ≤ pr A) :
    ∃ w : G → ℝ, len (defects w) ≤ 2^b ∧ 1/2^(a+b) ≤ pr (fun x => A x ∧ w x = f x) := by
  obtain ⟨L,hl,hf⟩ := h
  let R := fun (w : G → ℝ) x => A x ∧ w x = f x
  have he : ∀ x, A x → ∃ w ∈ L, R w x := by
    intro x hx
    obtain ⟨w,hw,he⟩ := hf x
    exact ⟨w,hw,hx,he⟩
  obtain ⟨w,hw,hh⟩ := frequent R (by norm_num : (2:ℝ) ≤ 2) hl.1 ha he
  exact ⟨w,hl.2 _ hw,hh⟩

omit [Fintype G] [Fintype U] in
theorem vertex_map (φ : U →+ G) (i : Idx) (u : Box U) :
    φ (vertex i u) = vertex i (φ u.1,φ u.2.1,φ u.2.2.1,φ u.2.2.2) := by
  simp only [vertex,shift,addAt,map_add,apply_ite φ,map_zero]

theorem palette {D : Finset ℝ} (hF : Family l F) (hD : len D ≤ 2^l) (h : parts g F D)
    (φ : U →+ G) : Frame (5*l) (delta (fun z => g (φ z))) := by
  let X := fun u : Box U => φ u.1
  let A := fun u : Box U => φ u.2.1
  let B := fun u : Box U => φ u.2.2.1
  let C := fun u : Box U => φ u.2.2.2
  have h₁ := hF.pull X (fun _ _ => map_add _ _ _)
  have h₂ := hF.pull A (fun _ _ => map_add _ _ _)
  have h₃ := hF.pull B (fun _ _ => map_add _ _ _)
  have h₄ := hF.pull C (fun _ _ => map_add _ _ _)
  rw [show 5*l = l+l+l+l+l by omega]
  refine ⟨_,((((Family.fixed hD).add h₁).add h₂).add h₃).add h₄,?_⟩
  intro u
  have he : delta (fun z => g (φ z)) u = delta g (X u,A u,B u,C u) := by
    simp only [delta,X,A,B,C,vertex_map]
  rw [he]
  obtain ⟨v,hv,t,ht,he⟩ := mem_add.mp (h (X u) (A u) (B u) (C u))
  obtain ⟨w,hw,s,hs,rfl⟩ := mem_add.mp hv
  obtain ⟨z,hz,r,hr,rfl⟩ := mem_add.mp hw
  obtain ⟨d,hd,q,hq,rfl⟩ := mem_add.mp hz
  rw [← he]
  have hhit (i t) (h : t ∈ atPt F i) : hits F i t := mem_image.mp h
  exact ((((hits_fixed hd).add (hits.pull X u (hhit _ _ hq))).add (hits.pull A u (hhit _ _ hr))).add
    (hits.pull B u (hhit _ _ hs))).add (hits.pull C u (hhit _ _ ht))

#print axioms Frame.freeze
#print axioms palette

theorem slice_defect {w : Box G → ℝ} (t : Trip G) (h : len (defects w) ≤ 2^l) :
    len (defects (fun x => w (x,t))) ≤ 2^(l+l) := by
  have hs : defects (fun x => w (x,t)) ⊆
      (defects w + {w (0,t)} - defects w) := by
    intro z hz
    obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hz
    refine mem_sub.mpr ⟨_,add_mem_add (defect_mem w (x,t) (y,0)) (mem_singleton_self _),
      _,defect_mem w (y,0) (0,t),?_⟩
    simp only [defect,Prod.mk_add_mk,add_zero,zero_add]
    abel
  rw [pow_add]
  apply (len_mono hs).trans
  apply (len_sub _ _).trans
  apply mul_le_mul _ h (len_nonneg _) (by positivity)
  exact (len_add _ _).trans (by simpa [len] using h)

theorem Frame.slice {w : Box G → ℝ} (t : Trip G) (hw : Frame l w) :
    Frame (l+l) (fun x => w (x,t)) := by
  obtain ⟨L,hl,hh⟩ := hw
  let φ := fun x : G => (x,t)
  refine ⟨Cube.pull L φ,⟨(len_image _ _).trans (hl.1.trans
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))),?_⟩,fun x => hits.pull φ x (hh _)⟩
  intro p hp
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
  exact slice_defect t (hl.2 q hq)

#print axioms Frame.slice
end Cyclic.Denom.Return
end
