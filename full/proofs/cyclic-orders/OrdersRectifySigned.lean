import OrdersRectifyInterval

/-! The same slope works on both halves. The bound is
independent of the length of the interval. -/
noncomputable section
namespace Cyclic.Orders.Joint.Rectify
open Finset
open NearFour.Metric (Close)
open scoped Classical BigOperators
set_option autoImplicit false
variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup G]
  {π : E →+ G} {L R : ℝ} {M : ℕ}

theorem signed (h : Long π L) (f : ℤ → G) (hf : f 0 = 0)
    (hR : 8*R ≤ L)
    (ha : ∀ i j : ℤ, i.natAbs ≤ M → j.natAbs ≤ M → (i+j).natAbs ≤ M →
      Close π R (f i+f j-f (i+j))) :
    ∃ b : G, M • b = f M ∧ ∀ i : ℤ, i.natAbs ≤ M → Close π (3*R) (f i-i • b) := by
  have hp (i j : ℕ) (h : i+j ≤ M) :
      Close π R (f i+f j-f (↑(i+j):ℤ)) := by
    rw [Nat.cast_add]
    exact ha _ _ (by omega) (by omega) (by omega)
  obtain ⟨b,hb,hb'⟩ := interval h (fun i => f i) (by simpa using hf) hR hp
  have hr : 0 ≤ R := by
    obtain ⟨_,h',_⟩ := hp 0 0 (by omega)
    exact (norm_nonneg _).trans h'
  refine ⟨b,hb,?_⟩
  intro i hi
  rcases i.eq_nat_or_neg with ⟨n,rfl|rfl⟩
  · rw [natCast_zsmul]
    exact (hb' n (by simpa using hi)).mono (by linarith)
  have hh := ha (-(n:ℤ)) (n:ℤ) hi (by simpa using hi) (by simp)
  rw [neg_add_cancel,hf,sub_zero] at hh
  have ht := sub hh (hb' n (by simpa using hi))
  rw [neg_smul,natCast_zsmul,show 3*R=R+(R+R) by ring]
  convert ht using 1
  abel

variable {I : Type}

def Within (N : I → ℕ) (x : I → ℤ) := ∀ i, (x i).natAbs ≤ N i

lemma within_zero (N : I → ℕ) : Within N 0 := fun _ => by simp

lemma axis_iff (N : I → ℕ) (i : I) (z : ℤ) :
    Within N (Pi.single i z) ↔ z.natAbs ≤ N i := by
  constructor
  · intro h
    simpa using h i
  intro h j
  by_cases he : j=i
  · subst j
    simpa using h
  simp [he]

theorem axes (h : Long π L) (N : I → ℕ) (f : (I → ℤ) → G) (hf : f 0 = 0)
    (hR : 8*R ≤ L)
    (ha : ∀ i j, Within N i → Within N j → Within N (i+j) → Close π R (f i+f j-f (i+j))) :
    ∃ b : I → G, ∀ i, ∀ z : ℤ, z.natAbs ≤ N i → Close π (3*R) (f (Pi.single i z)-z • b i) := by
  have H (i) (z w : ℤ) (hz : z.natAbs ≤ N i) (hw : w.natAbs ≤ N i) (hs : (z+w).natAbs ≤ N i) :
      Close π R (f (Pi.single i z)+f (Pi.single i w)-f (Pi.single i (z+w))) := by
    rw [Pi.single_add]
    exact ha _ _ ((axis_iff ..).mpr hz) ((axis_iff ..).mpr hw)
      (by rw [← Pi.single_add]; exact (axis_iff ..).mpr hs)
  choose b _ hb using fun i =>
    signed h (fun z => f (Pi.single i z)) (by simpa using hf) hR (H i)
  exact ⟨b,hb⟩

#print axioms axes
end Cyclic.Orders.Joint.Rectify
end
