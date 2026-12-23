import SharpDescentBalanceTrunc

/-! The lower quotient accepts the original period. Every character test
on it lifts to an admissible test with exactly the same numerical value. -/
noncomputable section
namespace Cyclic.Sharp.Balance.Trunc
open Coord Vertical Finset
open scoped Classical
set_option autoImplicit false

variable {d p : ℕ} (G : Model d) (k : ℕ)

@[simp] lemma drop_zero : drop G k 0 = 0 := rfl

lemma drop_mul (x y : Vec d) : drop G k (G.mul x y) =
    (model G k).mul (drop G k x) (drop G k y) := (project_mul G k x y).symm

lemma drop_inv (x : Vec d) :
    drop G k (G.inv x) = (model G k).inv (drop G k x) := by
  symm
  apply (model G k).inv_unique
  rw [← drop_mul,G.mul_inv,drop_zero]

lemma drop_comm (x y : Vec d) : drop G k (G.comm x y) =
    (model G k).comm (drop G k x) (drop G k y) := by
  simp only [Model.comm,drop_mul,drop_inv]

lemma drop_equiv {x y : Vec d} (h : G.EquivMod x y) :
    (model G k).EquivMod (drop G k x) (drop G k y) := by
  rw [Model.EquivMod,← drop_inv,← drop_mul]
  exact drop_integral G k h

def cycle (g : Cycle G p) : Cycle (model G k) p where
  path n := drop G k (g.path n)
  curve i := g.curve (key G k i)
  zero := by rw [g.zero,drop_zero]
  periodic x y h := drop_equiv G k (g.periodic x y h)

lemma pairing_drop (l : Z (dim G k)) (x : Vec d) :
    pairing (pad G k l) x = pairing l (drop G k x) := by
  symm
  refine Fintype.sum_of_injective (key G k) (key_inj G k)
    (fun i => (l i:ℝ) * drop G k x i) (fun i => ((pad G k l i:ℤ):ℝ)*x i) ?_ ?_
  · intro i hi
    have h : ¬ G.w i < k := fun h => hi (key_surj G k i h)
    rw [pad_high G k l h,Int.cast_zero,zero_mul]
  · intro i
    rw [pad_key]; rfl

lemma drop_axis (i : Fin (dim G k)) (r : ℝ) :
    drop G k (axis (key G k i) r) = axis i r := by
  funext j
  simp only [drop,axis,(key_inj G k).eq_iff]

lemma drop_axis_high (i : Fin d) (h : ¬ G.w i < k) (r : ℝ) :
    drop G k (axis i r) = 0 := by
  funext j
  have he : key G k j ≠ i := fun e => h (e ▸ key_low G k j)
  exact if_neg he

def test (L : Test (model G k)) : Test G where
  k := L.k
  pos := L.pos
  le := L.le
  l := pad G k L.l
  ne := by
    intro he
    apply L.ne
    funext i
    simpa using congrFun he (key G k i)
  support := by
    intro i hi
    by_cases h : G.w i < k
    · obtain ⟨i,rfl⟩ := key_surj G k i h
      rw [pad_key]
      exact L.support i hi
    · exact pad_high G k _ h
  kills := by
    intro i j hij
    rw [pairing_drop,drop_comm]
    by_cases hi : G.w i < k
    · by_cases hj : G.w j < k
      · obtain ⟨i,rfl⟩ := key_surj G k i hi
        obtain ⟨j,rfl⟩ := key_surj G k j hj
        rw [drop_axis,drop_axis]
        exact L.kills i j hij
      · simp [drop_axis_high G k j hj,Model.comm]
    · simp [drop_axis_high G k i hi,Model.comm]

lemma drop_lead (j : ℕ) (g : ℤ → Vec d) :
    drop G k (lead j g) = lead j (fun n => drop G k (g n)) := by
  unfold lead
  split <;> rfl

theorem test_value (L : Test (model G k)) (g : ℤ → Vec d) :
    (test G k L).value g = L.value (fun n => drop G k (g n)) := by
  simp only [Test.value,test,pairing_drop,drop_lead]

theorem avoid (T : Finset (Test (model G k))) (g : Cycle G p)
    (h : Avoid (T.image (test G k)) g.path) : Avoid T (cycle G k g).path := by
  intro L hL
  have he := h _ (mem_image_of_mem (test G k) hL)
  rw [Test.hit,test_value] at he
  exact he

#print axioms cycle
#print axioms test_value
#print axioms avoid

end Cyclic.Sharp.Balance.Trunc
