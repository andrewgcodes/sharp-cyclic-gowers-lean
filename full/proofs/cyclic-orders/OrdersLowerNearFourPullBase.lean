import OrdersPartnersNearFourFiniteDefs
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! The bounded portion of the free lattice embeds into the character
group of the dual grid. The modulus is chosen to detect equality of an
entire word, even when every letter uses the full coordinate range. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Pull
open Finset
open Sharp (Z Grid)
open scoped Classical Pointwise BigOperators
set_option autoImplicit false
variable {M d D l : ℕ}

abbrev Dual (M d : ℕ) := Fourier.Char (Grid M d)

def code (M d : ℕ) : Z d →+ Fourier.Char (Dual M d) :=
  AddChar.doubleDualEmb.comp (AddMonoidHom.mk' (Sharp.red M)
    (fun x y => funext fun i => Int.cast_add (x i) (y i)))

lemma code_inj {x y : Z d} [NeZero M] (h : code M d x = code M d y)
    (hb : ∀ i, (x i - y i).natAbs < M) : x = y := by
  have he : Sharp.red M x = Sharp.red M y := AddChar.doubleDualEmb_injective h
  funext i
  have hd : (M:ℤ) ∣ x i - y i :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (y i) (x i) M).mp (congrFun he.symm i)
  exact sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd
    (by rw [Int.abs_eq_natAbs]; exact Nat.cast_lt.mpr (hb i)))

lemma code_injOn [NeZero M] {S : Finset (Z d)}
    (hb : ∀ x ∈ S, ∀ i, (x i).natAbs ≤ D) (hm : D+D < M) :
    Set.InjOn (code M d) S := by
  intro x hx y hy he
  exact code_inj he fun i => (Int.natAbs_sub_le _ _).trans_lt
    ((Nat.add_le_add (hb x hx i) (hb y hy i)).trans_lt hm)

lemma diff_bound {S : Finset (Z d)} {X : Type} (u : Z d → X)
    (hb : ∀ x ∈ S, ∀ i, (x i).natAbs ≤ D) {v : Z d} (hv : v ∈ partDiff S u) (i : Fin d) :
    (v i).natAbs ≤ D+D := by
  obtain ⟨x,hx,y,hy,_,rfl⟩ := mem_partDiff.mp hv
  exact (Int.natAbs_sub_le (x i) (y i)).trans (Nat.add_le_add (hb x hx i) (hb y hy i))

lemma word_bound {T : Finset (Z d)} (ht : ∀ x ∈ T, ∀ i, (x i).natAbs ≤ D)
    {z : Z d} (hz : z ∈ l • T) (i : Fin d) : (z i).natAbs ≤ l*D := by
  induction l generalizing z with
  | zero =>
    rw [zero_nsmul,mem_zero] at hz
    simp [hz]
  | succ l ih =>
    rw [succ_nsmul] at hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp hz
    rw [Nat.succ_mul]
    exact (Int.natAbs_add_le (x i) (y i)).trans (Nat.add_le_add (ih hx) (ht _ hy i))

variable {G H X Y : Type} [AddCommGroup G] [AddCommGroup H]

lemma lift_word [DecidableEq G] [DecidableEq H] {S : Finset G} {T : Finset H}
    (f : G →+ H) (h : ∀ y ∈ T, ∃ x ∈ S, f x = y) {z : H} (hz : z ∈ l • T) :
    ∃ x ∈ l • S, f x = z := by
  induction l generalizing z with
  | zero =>
    rw [zero_nsmul,mem_zero] at hz
    exact ⟨0,by rw [zero_nsmul,mem_zero],(map_zero f).trans hz.symm⟩
  | succ l ih =>
    rw [succ_nsmul] at hz ⊢
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
    obtain ⟨x,hx,rfl⟩ := ih ha
    obtain ⟨y,hy,rfl⟩ := h b hb
    exact ⟨x+y,add_mem_add hx hy,map_add f _ _⟩

lemma pull_diff [DecidableEq H] {S : Finset G} (f : G →+ H) (r : H → G)
    (hr : ∀ x ∈ S, r (f x) = x) (u : G → X) {y : H}
    (hy : y ∈ partDiff (S.image f) (u ∘ r)) : ∃ x ∈ partDiff S u, f x = y := by
  obtain ⟨a,ha,b,hb,he,rfl⟩ := mem_partDiff.mp hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
  simp only [Function.comp_apply,hr x hx,hr z hz] at he
  exact ⟨x-z,mem_partDiff.mpr ⟨x,hx,z,hz,he,rfl⟩,map_sub f _ _⟩

lemma pull_word [NeZero M] {S : Finset (Z d)} (r : Fourier.Char (Dual M d) → Z d)
    (hr : ∀ x ∈ S, r (code M d x) = x)
    (hb : ∀ x ∈ S, ∀ i, (x i).natAbs ≤ D)
    (hm : (D+D)+l*(D+D) < M) (u : Z d → X) (v : Z d → Y)
    {x y : Z d} (hx : x ∈ S) (hy : y ∈ S)
    (hz : code M d x - code M d y ∈ l •
      (partDiff (S.image (code M d)) (u ∘ r) ∪ partDiff (S.image (code M d)) (v ∘ r))) :
    x-y ∈ l • (partDiff S u ∪ partDiff S v) := by
  let L := partDiff S u ∪ partDiff S v
  have ht (a) (ha : a ∈ L) (i : Fin d) : (a i).natAbs ≤ D+D := by
    rcases mem_union.mp ha with h|h
    · exact diff_bound u hb h i
    · exact diff_bound v hb h i
  obtain ⟨z,hz',he⟩ := lift_word (S := L) (code M d) (by
    intro a ha
    rcases mem_union.mp ha with h|h
    · obtain ⟨w,hw,rfl⟩ := pull_diff _ _ hr u h
      exact ⟨w,mem_union_left _ hw,rfl⟩
    · obtain ⟨w,hw,rfl⟩ := pull_diff _ _ hr v h
      exact ⟨w,mem_union_right _ hw,rfl⟩) hz
  have hid : x-y = z := by
    apply code_inj ((map_sub _ _ _).trans he.symm)
    intro i
    have hxy : ((x-y) i).natAbs ≤ D+D :=
      (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hb _ hx i) (hb _ hy i))
    exact (Int.natAbs_sub_le _ _).trans_lt ((Nat.add_le_add hxy (word_bound ht hz' i)).trans_lt hm)
  rwa [hid]

#print axioms code_inj
#print axioms pull_word
end Cyclic.Orders.NearFour.Pull
end
