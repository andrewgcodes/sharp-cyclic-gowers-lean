import OrdersLayersCochainDefs

/-! A lifted radius t allows t rational horizontal moves and a
vertical error of radius t D. In particular this definition still
uses only the original zero ball when D vanishes. -/
noncomputable section
namespace Cyclic.Orders.Agreement.Moves
open Finset
open scoped Classical
set_option autoImplicit false
variable {H V : Type} [AddCommGroup H] [AddCommGroup V] [Module ℚ V]
  {k s t u v D : ℕ}

abbrev Space (H V : Type) := (H → ℚ) × V

def point (x : H) : H → ℚ := Pi.single x 1
def horizontal (c : Params k H) : H → ℚ := alt (fun w => point (slot w c))

def Small (B : Balls V) (D : ℕ) (R : Params k H → V) (t : ℕ) (x : Space H V) :=
  ∃ u ≤ t, ∃ (c : Fin u → Params k H) (q : Fin u → ℚ),
    x.1 = ∑ i, q i • horizontal (c i) ∧ B.near (t*D) (x.2 + ∑ i, q i • R (c i))

variable {B : Balls V} {R : Params k H → V} {x y : Space H V}

theorem Small.zero (B : Balls V) (D : ℕ) (R : Params k H → V) (t : ℕ) :
    Small B D R t 0 := by
  refine ⟨0,Nat.zero_le _,Fin.elim0,Fin.elim0,by simp,?_⟩
  simpa using B.zero (t*D)

theorem Small.mono (h : Small B D R s x) (hst : s ≤ t) : Small B D R t x := by
  obtain ⟨u,hu,c,q,he,hz⟩ := h
  exact ⟨u,hu.trans hst,c,q,he,B.mono (Nat.mul_le_mul_right _ hst) hz⟩

theorem Small.scale (h : Small B D R t x) (hB : Short.Lift.Stable B) (a : ℚ) :
    Small B D R t (a • x) := by
  obtain ⟨u,hu,c,q,he,hz⟩ := h
  refine ⟨u,hu,c,fun i => a*q i,?_,?_⟩
  · simp only [Prod.smul_fst,he,smul_sum,mul_smul]
  simpa only [Prod.smul_snd,smul_add,smul_sum,mul_smul] using hB a hz

omit [AddCommGroup H] in
lemma joint {W : Type} [AddCommGroup W] [Module ℚ W] (f : Params k H → W)
    (c : Fin u → Params k H) (c' : Fin v → Params k H) (q : Fin u → ℚ) (q' : Fin v → ℚ) :
    ∑ i, Fin.append q q' i • f (Fin.append c c' i) =
      (∑ i, q i • f (c i)) + ∑ i, q' i • f (c' i) := by
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left,Fin.append_right]

theorem Small.add (h : Small B D R s x) (h' : Small B D R t y) : Small B D R (s+t) (x+y) := by
  obtain ⟨u,hu,c,q,he,hz⟩ := h
  obtain ⟨v,hv,c',q',he',hz'⟩ := h'
  refine ⟨u+v,Nat.add_le_add hu hv,Fin.append c c',Fin.append q q',?_,?_⟩
  · rw [joint,Prod.fst_add,he,he']
  rw [joint,Prod.snd_add,add_mul,add_add_add_comm]
  exact B.triangle hz hz'

def lifted (B : Balls V) (hB : Short.Lift.Stable B) (D : ℕ) (R : Params k H → V) :
    Balls (Space H V) where
  near := Small B D R
  zero := Small.zero B D R
  inv := fun h => by simpa only [neg_one_smul] using h.scale hB (-1)
  mono := fun hst h => h.mono hst
  triangle := fun h h' => h.add h'

theorem stable (B : Balls V) (hB : Short.Lift.Stable B) (D : ℕ) (R : Params k H → V) :
    Short.Lift.Stable (lifted B hB D R) := fun a _ _ h => Small.scale h hB a

def basis (x : H) : Space H V := (point x,0)
def vertical (v : V) : Space H V := (0,v)

theorem move (B : Balls V) (hB : Short.Lift.Stable B) (D : ℕ) (R : Params k H → V)
    (c : Params k H) :
    (lifted B hB D R).near 1 (alt (fun w => basis (slot w c)) - vertical (R c)) := by
  refine ⟨1,le_rfl,fun _ => c,fun _ => 1,?_,?_⟩
  · simp [alt,horizontal,basis,vertical,Prod.fst_sum]
  simp [alt,basis,vertical,Prod.snd_sum,B.zero]

def Fills (B : Balls V) (t L : ℕ) (R : Params k H → V) : Prop :=
  ∀ {u : ℕ}, u ≤ t → ∀ (c : Fin u → Params k H) (q : Fin u → ℚ),
    (∑ i, q i • horizontal (c i)) = 0 → B.near L (∑ i, q i • R (c i))

theorem project {L : ℕ} (h : Small B D R t x) (hz : x.1 = 0)
    (hf : Fills B t L R) : B.near (t*D+L) x.2 := by
  obtain ⟨u,hu,c,q,he,hv⟩ := h
  simpa only [add_sub_cancel_right] using B.minus hv (hf hu c q (he.symm.trans hz))

#print axioms stable
#print axioms move
#print axioms project
end Cyclic.Orders.Agreement.Moves
end
