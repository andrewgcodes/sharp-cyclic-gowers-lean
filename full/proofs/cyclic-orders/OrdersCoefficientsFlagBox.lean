import OrdersFibreExactFourKernelDefs

noncomputable section
namespace Cyclic.Orders.Flag
open Finset NearFour.Exact
open scoped Classical BigOperators Pointwise
set_option autoImplicit false
variable {p m d n N : ℕ} {U : Fin m → ZMod p} {V : Fin d → ZMod p}
  {u v : ZMod p}

theorem box_append (hu : InBox U n u) (hv : InBox V n v) :
    InBox (Fin.append U V) n (u+v) := by
  obtain ⟨a,ha,rfl⟩ := hu
  obtain ⟨b,hb,rfl⟩ := hv
  refine ⟨Fin.append a b,fun i => ?_,?_⟩
  · cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact ha _
    | right i => rw [Fin.append_right]; exact hb _
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]

theorem box_neg (hu : InBox U n u) : InBox U n (-u) := by
  obtain ⟨a,ha,rfl⟩ := hu
  exact ⟨fun i => -a i,fun i => by simpa only [Int.natAbs_neg] using ha i,
    by simp only [neg_smul,sum_neg_distrib]⟩

theorem box_mono (hu : InBox U n u) (hn : n ≤ N) : InBox U N u := by
  obtain ⟨a,ha,rfl⟩ := hu
  exact ⟨a,fun i => (ha i).trans (Nat.pow_le_pow_right (by decide) hn),rfl⟩

theorem box_sub (hu : InBox U n u) (hv : InBox U n v) : InBox U (n+1) (u-v) := by
  obtain ⟨a,ha,rfl⟩ := hu
  obtain ⟨b,hb,rfl⟩ := hv
  refine ⟨fun i => a i - b i,fun i => ?_,?_⟩
  · rw [pow_succ,mul_two]
    exact (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (ha i) (hb i))
  · simp only [sub_smul,sum_sub_distrib]

theorem box_difference {P Q : Finset (ZMod p)}
    (hP : ∀ a ∈ P, InBox U n a) (hQ : ∀ b ∈ Q, InBox V n b) :
    ∀ x ∈ P-Q, InBox (Fin.append U V) n x := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hx
  rw [sub_eq_add_neg]
  exact box_append (hP a ha) (box_neg (hQ b hb))

#print axioms box_difference
#print axioms box_sub
end Cyclic.Orders.Flag
end
