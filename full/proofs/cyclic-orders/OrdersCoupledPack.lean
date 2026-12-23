import OrdersCoupledOrder

/-! Maximality with respect to separation yields one
local denominator per short sum. All comparisons occur in
the original additive group. -/
noncomputable section
namespace Cyclic.Orders.Joint.Coupled
open Finset Function
open NearFour.Exact
open NearFour.Anchor (read read_apply input Z realZ realZ_bound)
open NearFour.Metric (Close)
open NearFour (Vec)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
variable {G : Type} [AddCommGroup G] {S : Set G} {m r K p : ℕ}
variable {π : Vec r →+ G} {u : Fin m → G} {H : ℝ}

section
open NearFour.Anchor (read_cons)

def Separate (π : Vec r →+ G) (u : Fin m → G) (K : ℕ) (H : ℝ) :=
  ∀ x y : Fin m → Fin (K+1),
    Close π H (read u (input K x) - read u (input K y)) → x = y

theorem maximal {e : G} (hf : Separate π u K H) (he : ¬ Separate π (Fin.cons e u) K H) :
    Represents π u K H e := by
  unfold Separate at he
  push Not at he
  obtain ⟨x,y,he,hne⟩ := he
  rw [read_cons,read_cons] at he
  have haux (v w : Fin (m+1) → Fin (K+1))
      (h : Close π H ((v 0).val • e + read u (input K (fun i => v i.succ)) -
        ((w 0).val • e + read u (input K (fun i => w i.succ)))))
      (ht : (w 0).val < (v 0).val) :
      Represents π u K H e := by
    refine ⟨(v 0).val-(w 0).val,by omega,by omega,
      input K (fun i => w i.succ) - input K (fun i => v i.succ),?_,?_⟩
    · intro i
      simp only [Pi.sub_apply,input]
      omega
    rw [map_sub,sub_nsmul e ht.le]
    convert h using 1
    abel
  rcases lt_trichotomy (x 0).val (y 0).val with h|h|h
  · exact haux y x (by rw [← neg_sub];exact he.neg) h
  · rw [h,add_sub_add_left_eq_sub] at he
    have hh := hf _ _ he
    exact False.elim (hne (funext fun i => Fin.cases (Fin.ext h) (fun j => congrFun hh j) i))
  exact haux x y he h

#print axioms maximal
end

/-! Represent every bounded combination of sums of the
list by an integer word on the original generators. -/
section
open NearFour.Anchor (box mem_box card_box read_bound)
open Denom.Exact (ev)
variable {k M : ℕ} {v : Fin k → G}

def seed (v : Fin k → G) : Set G := insert 0 (Set.range v)

lemma word_seed {x : G} (h : x ∈ seed v) :
    ∃ z : Z k, (∀ i, (z i).natAbs ≤ 1) ∧ read v z = x := by
  rcases h with hz|⟨i,rfl⟩
  · exact ⟨0,by simp,by rw [map_zero,hz]⟩
  refine ⟨Pi.single i 1,?_,?_⟩
  · intro j
    simp [Pi.single_apply]
    split <;> simp
  simp [read_apply,Pi.single_apply]

lemma word_sum {x : G} (h : x ∈ sums K (seed v)) :
    ∃ z : Z k, (∀ i, (z i).natAbs ≤ K) ∧ read v z = x := by
  obtain ⟨f,hf,hx⟩ := (sums_iff _).mp h
  choose z hz he using fun i => word_seed (hf i)
  refine ⟨∑ i, z i,?_,by rw [map_sum];simpa only [he] using hx⟩
  intro j
  rw [Finset.sum_apply]
  apply (Int.natAbs_sum_le ..).trans
  simpa using sum_le_sum (s:=univ) (fun i _ => hz i j)

lemma packed (hu : ∀ i, u i ∈ sums K (seed v)) (hm : m ≤ K^3) (hK : K^5 ≤ M) :
    ∃ f : (Fin m → Fin (K+1)) → Z k, ∀ a, f a ∈ box k M ∧
      read v (f a) = read u (input K a) := by
  choose z hz he using fun i => word_sum (hu i)
  refine ⟨fun a => read z (input K a),fun a => ⟨mem_box.mpr fun i => ?_,?_⟩⟩
  · have ha (j) : (input K a j).natAbs ≤ K := by
      change (↑(a j).val:ℤ).natAbs ≤ K
      rw [Int.natAbs_natCast]
      omega
    apply (read_bound hz ha i).trans
    calc m*K*K ≤ K^3*K*K := by gcongr
         _ = K^5 := by ring
         _ ≤ M := hK
  change read v (read z (input K a)) = _
  rw [read_apply z,map_sum,read_apply u]
  exact sum_congr rfl (fun i _ => by rw [map_zsmul,he])

#print axioms packed
end

end Cyclic.Orders.Joint.Coupled
end
