import SharpControlLower

/-! If the resonant coordinate already has weight one, its correction
vanishes identically. Delete it by taking the coordinate subgroup,
retaining its exact intersection with the ambient integer lattice. -/
noncomputable section
namespace Cyclic.Sharp.Balance.Omit
open Coord
set_option autoImplicit false
variable {d p : ℕ} {G : Model (d+1)} {i : Fin (d+1)}

def put (i : Fin (d+1)) (x : Vec d) : Vec (d+1) := i.insertNth 0 x
def get (i : Fin (d+1)) (x : Vec (d+1)) : Vec d := i.removeNth x

@[simp] lemma put_self (x : Vec d) : put i x i = 0 := Fin.insertNth_apply_same _ _ _
@[simp] lemma put_at (x : Vec d) (j : Fin d) : put i x (i.succAbove j) = x j :=
  Fin.insertNth_apply_succAbove _ _ _ _

lemma get_at (x : Vec (d+1)) (j : Fin d) : get i x j = x (i.succAbove j) := rfl
@[simp] lemma get_put (x : Vec d) : get i (put i x) = x := Fin.removeNth_insertNth _ _ _
lemma put_get {x : Vec (d+1)} (hx : x i = 0) : put i (get i x) = x := by
  funext j
  by_cases h : j = i
  · subst j;rw [put_self,hx]
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  rw [put_at,get_at]

lemma put_inj (i : Fin (d+1)) : Function.Injective (put i) :=
  Function.LeftInverse.injective (show Function.LeftInverse (get i) (put i) from get_put)

lemma put_int {x : Vec d} (hx : integral x) : integral (put i x) := by
  intro j
  by_cases h : j = i
  · subst j;exact ⟨0,by simp⟩
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  rw [put_at]
  exact hx k

lemma put_continuous (i : Fin (d+1)) : Continuous (put i) := by
  apply continuous_pi
  intro j
  by_cases h : j = i
  · subst j;simp only [put_self];exact continuous_const
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq h
  simp only [put_at]
  exact continuous_apply _

lemma put_word {f : Vec d → Vec d → Vec d}
    (h : ∀ j, Word (G.w ∘ i.succAbove) (G.w (i.succAbove j)) (fun x y => f x y j)) :
    WMap (G.w ∘ i.succAbove) G (fun x y => put i (f x y)) := by
  intro j
  by_cases e : j = i
  · subst j;simp only [put_self];exact Word.zero
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq e
  simp only [put_at]
  exact h k

def op (G : Model (d+1)) (i : Fin (d+1)) (x y : Vec d) : Vec d :=
  get i (G.mul (put i x) (put i y))

lemma law (G : Model (d+1)) (i : Fin (d+1)) (j : Fin d) :
    Cross (G.w ∘ i.succAbove) (G.w (i.succAbove j)) (fun x y => op G i x y j - (x j + y j)) := by
  have h := Word.apply_cross (G.law (i.succAbove j))
    (x := fun x _ => put i x) (y := fun _ y => put i y)
    (put_word (i := i) (f := fun x _ => x) Word.fst)
    (put_word (i := i) (f := fun _ y => y) Word.snd)
  have hz : put i 0 = 0 := put_get (x := 0) rfl
  simpa only [op,get_at,hz,G.mul_zero,G.zero_mul,put_at,Pi.zero_apply,zero_add,add_zero,
    sub_self,sub_zero] using h.mixed

lemma ordered (G : Model (d+1)) (i : Fin (d+1)) (x y : Vec d)
    (he : ∀ a b, x a ≠ 0 → y b ≠ 0 → a ≤ b) : op G i x y = x+y := by
  rw [op,G.ordered]
  · funext j;rw [get_at,Pi.add_apply,put_at,put_at];rfl
  intro a b ha hb
  obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq (show a ≠ i from fun e => ha (e ▸ put_self _))
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq (show b ≠ i from fun e => hb (e ▸ put_self _))
  rw [put_at] at ha hb
  exact i.strictMono_succAbove.monotone (he j k ha hb)

lemma put_mul (hi : G.w i = 1) (x y : Vec d) :
    put i (op G i x y) = G.mul (put i x) (put i y) :=
  put_get (by rw [G.mul_low (G.level_one _) (G.level_one _) i (by omega),put_self,put_self,add_zero])

def model (hi : G.w i = 1) : Model d where
  w := G.w ∘ i.succAbove
  positive _ := G.positive _
  degree _ := G.degree _
  sorted := G.sorted.comp i.strictMono_succAbove.monotone
  mul := op G i
  assoc x y z := put_inj i (by simp only [put_mul hi,G.assoc])
  ordered := ordered G i
  law := law G i
  mul_integral hx hy j := G.mul_integral (put_int hx) (put_int hy) (i.succAbove j)

variable (hi : G.w i = 1)

theorem cost_lt : cost (model hi) < cost G := by
  unfold cost
  rw [Fin.sum_univ_succAbove G.w i,hi]
  exact Nat.lt_add_of_pos_left (by decide)

lemma equiv {x y : Vec d} :
    (model hi).EquivMod x y ↔ G.EquivMod (put i x) (put i y) := by
  rw [Model.equiv_iff,Model.equiv_iff]
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨_,put_int hb,(put_mul hi _ _).symm⟩
  rintro ⟨b,hb,he⟩
  have hv := congrFun he i
  rw [G.mul_low (G.level_one _) (G.level_one _) _ (by omega),put_self,put_self,zero_add] at hv
  exact ⟨get i b,fun j => hb (i.succAbove j),put_inj i
    ((put_mul hi _ _).trans (by rw [put_get hv,he]))⟩

theorem on_space : ∃ q : (model hi).Space → G.Space, Continuous q ∧
    ∀ x, q ((model hi).project x) = G.project (put i x) :=
  descend_map (put_continuous i) (fun h => (equiv hi).mp h)

theorem reduce (g : Cycle G p) (hb : curveGrading.deg (G.w i - 1) (fun n => g.path n i)) :
    ∃ g' : Cycle (model hi) p, ∀ n, put i (g'.path n) = g.path n := by
  rw [hi] at hb
  obtain ⟨c,hc⟩ := curve_expansion hb
  have he (n : ℤ) : g.path n i = 0 := by
    have ht := (hc n).trans (show (∑ a ∈ Finset.range (1-1+1), c a * (n:ℝ)^a) =
      ∑ a ∈ Finset.range (1-1+1), c a * ((0:ℤ):ℝ)^a by simp)
    exact ht.trans ((hc 0).symm.trans (congrFun g.zero i))
  refine ⟨⟨fun n => get i (g.path n),fun j => g.curve (i.succAbove j),?_,?_⟩,
    fun n => put_get (he n)⟩
  · rw [g.zero];rfl
  intro a b hab
  apply (equiv hi).mpr
  rw [put_get (he a),put_get (he b)]
  exact g.periodic a b hab

#print axioms model
#print axioms cost_lt
#print axioms reduce
end Cyclic.Sharp.Balance.Omit
