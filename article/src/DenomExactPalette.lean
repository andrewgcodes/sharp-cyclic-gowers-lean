import DenomExactRows

/-! Freeze the four hierarchy functions, their tags and the constant on
cubes internal to the retained set. A finite family of translated boxes
encodes these choices without requiring distinct vertices. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Denom.Exact
open Counting Cube
set_option autoImplicit false

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V]
variable {a b c d e n : ℕ} {K : ℝ}


abbrev Catalog (V : Type) (d : ℕ) := Finset (V × (Fin d → V))

def Covers (b : ℕ) (L : Catalog V d) (v : V) :=
  ∃ l ∈ L, IBox b l.2 (v-l.1)

def join (L : Catalog V d) (R : Catalog V e) : Catalog V (d+e) :=
  (L ×ˢ R).image (fun u => (u.1.1+u.2.1, Fin.append u.1.2 u.2.2))

theorem Covers.add {L : Catalog V d} {R : Catalog V e} {v w : V}
    (h : Covers b L v) (h' : Covers b R w) : Covers b (join L R) (v+w) := by
  obtain ⟨l,hl,hv⟩ := h
  obtain ⟨r,hr,hw⟩ := h'
  refine ⟨(l.1+r.1,Fin.append l.2 r.2),mem_image.mpr ⟨(l,r),mem_product.mpr ⟨hl,hr⟩,rfl⟩,?_⟩
  dsimp only
  rw [show v+w-(l.1+r.1)=v-l.1+(w-r.1) by abel]
  exact hv.append hw

theorem join_len {L : Catalog V d} {R : Catalog V e}
    (hl : len L ≤ K^a) (hr : len R ≤ K^b) : len (join L R) ≤ K^(a+b) := by
  rw [pow_add]
  apply (len_image _ _).trans
  rw [len_prod]
  exact mul_le_mul hl hr (len_nonneg _) ((len_nonneg _).trans hl)

def consts (D : Finset V) : Catalog V 0 := D.image (fun v => (v,0))

theorem consts_cover {D : Finset V} {v : V} (hv : v ∈ D) (b : ℕ) :
    Covers b (consts D) v := by
  refine ⟨_,mem_image_of_mem _ hv,?_⟩
  dsimp only
  rw [sub_self]
  exact IBox.zero _ _

def HasModel (d b : ℕ) (R : ℝ) (p : H → V) : Prop :=
  ∃ (U : Fin d → V) (T : Finset V), len T ≤ R ∧
    ∀ x, ∃ t ∈ T, IBox b U (p x-t)

omit [Fintype H] [AddCommGroup H] in
theorem collect {P : Finset (H → V)} (hk : 0 < K) (hp : len P ≤ K^a)
    (h : ∀ p ∈ P, HasModel d b (K^c) p) :
    ∃ L : Catalog V d, len L ≤ K^(a+c) ∧
      ∀ x, ∀ v ∈ atPt P x, Covers b L v := by
  unfold HasModel at h
  choose! U T ht hw using h
  let L := P.biUnion fun p => (T p).image fun t => (t,U p)
  refine ⟨L,?_,?_⟩
  · rw [pow_add]
    exact (len_biUnion P _ (fun p hp => (len_image _ _).trans (ht p hp))).trans
      (mul_le_mul_of_nonneg_right hp (by positivity))
  · intro x v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    obtain ⟨t,ht',he⟩ := hw p hp x
    exact ⟨(t,U p),mem_biUnion.mpr ⟨p,hp,mem_image_of_mem _ ht'⟩,he⟩

def paletteLoss (a c : ℕ) := a+(a+c)+(a+c)+(a+c)+(a+c)
def paletteRank (d : ℕ) := 0+d+d+d+d

omit [Fintype H] in
theorem palette {g : H → V} {D : Finset V} {P : Finset (H → V)}
    (hk : 0 < K) (hp : len P ≤ K^a) (hd : len D ≤ K^a) (hg : parts g P D)
    (h : ∀ p ∈ P, HasModel d b (K^c) p) :
    ∃ L : Catalog V (paletteRank d), len L ≤ K^(paletteLoss a c) ∧
      ∀ u : Box H, Covers b L (delta g u) := by
  obtain ⟨L,hl,hL⟩ := collect hk hp h
  have hc : len (consts D) ≤ K^a := (len_image _ _).trans hd
  refine ⟨_,join_len (join_len (join_len (join_len hc hl) hl) hl) hl,?_⟩
  rintro ⟨x,r,s,t⟩
  obtain ⟨u,hu,v,hv,he⟩ := mem_add.mp (hg x r s t)
  obtain ⟨w,hw,y,hy,rfl⟩ := mem_add.mp hu
  obtain ⟨a,ha,z,hz,rfl⟩ := mem_add.mp hw
  obtain ⟨p,hp',q,hq,rfl⟩ := mem_add.mp ha
  rw [← he]
  exact ((((consts_cover hp' b).add (hL x q hq)).add (hL r z hz)).add
    (hL s y hy)).add (hL t v hv)

#print axioms palette

theorem internal_mass {A : H → Prop} (hk : 2 ≤ K) (ha : size H/K^a ≤ num A) :
    1/K^(a*8) ≤ pr (internal A) := by
  have hp : 0 < K := by linarith
  let f := fun _ : H => (0:H)
  have he : 1/K^a ≤ pr (half f (fun x _ _ => A x)) := by
    have h := (popular _ _).mpr ha
    rw [← pr_pad A (Trip H)] at h
    apply h.trans
    apply pr_mono
    intro u hu
    exact ⟨hu,by simp [cubeZero,Cube.deriv,f]⟩
  rw [le_pr,box_size] at he
  have hh := reflected f A (1/K^a) (by positivity) he
  rw [← valid_count,div_pow,one_pow,← pow_mul] at hh
  rw [le_pr,box_size]
  exact hh.trans (num_mono fun _ hv => hv.1)

theorem frozen {g : H → V} {D : Finset V} {P : Finset (H → V)} {A : H → Prop}
    (hk : 2 ≤ K) (ha : size H/K^e ≤ num A)
    (hp : len P ≤ K^a) (hd : len D ≤ K^a) (hg : parts g P D)
    (h : ∀ p ∈ P, HasModel d b (K^c) p) :
    ∃ (E : Box H → Prop) (U : Fin (1+paletteRank d) → V),
      1/K^(e*8+paletteLoss a c) ≤ pr E ∧
      ∀ u, E u → internal A u ∧ IBox b U (delta g u) := by
  obtain ⟨L,hl,hL⟩ := palette (by linarith : 0 < K) hp hd hg h
  let R := fun (l : V × (Fin (paletteRank d) → V)) (u : Box H) =>
    internal A u ∧ IBox b l.2 (delta g u-l.1)
  have hR : ∀ u, internal A u → ∃ l ∈ L, R l u := by
    intro u hu
    obtain ⟨l,hl,hv⟩ := hL u
    exact ⟨l,hl,hu,hv⟩
  obtain ⟨l,_,hr⟩ := frequent R hk hl (internal_mass hk ha) hR
  refine ⟨R l,Fin.append (fun _ : Fin 1 => l.1) l.2,hr,?_⟩
  intro u hu
  exact ⟨hu.1, by simpa only [add_sub_cancel] using (IBox.one l.1 b).append hu.2⟩

#print axioms internal_mass
#print axioms frozen
end Cyclic.Denom.Exact
end
