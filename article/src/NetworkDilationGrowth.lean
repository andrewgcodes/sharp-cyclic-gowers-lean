import NetworkDilationFinish

/-! The prime threshold is chosen only after all size estimates. The
polynomial bounds below use no prime, group, or readout parameter. -/

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Network.Dilation
open Counting
open Cube (values defects len pr)
set_option autoImplicit false

variable {H G V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup G] [AddCommGroup V]
variable {d k r n m T p e : ℕ} {B : ℚ}

open Denom.Exact (Growth)

def Moderate (f : ℕ → ℕ) := ∃ g, Growth g ∧ ∀ n : ℕ, 2 ≤ n → f n ≤ 2^(g n)

namespace Moderate
variable {f g : ℕ → ℕ}

lemma of_low (h : Growth f) : Moderate f := ⟨f,h,fun _ _ => Nat.lt_two_pow_self.le⟩

lemma const (k : ℕ) : Moderate (fun _ => k) := of_low (Growth.const _)

lemma two (h : Growth f) : Moderate (fun n => 2^(f n)) := ⟨f,h,fun _ _ => le_rfl⟩

lemma mul (hf : Moderate f) (hg : Moderate g) : Moderate (fun n => f n * g n) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,hu⟩ := hg
  exact ⟨_,ha.add hb,fun n hn => (Nat.mul_le_mul (he _ hn) (hu _ hn)).trans_eq
    (pow_add 2 (a n) (b n)).symm⟩

lemma add (hf : Moderate f) (hg : Moderate g) : Moderate (fun n => f n + g n) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,hu⟩ := hg
  refine ⟨_,(ha.add hb).add (Growth.const 1),?_⟩
  intro n hn
  have hl := (he _ hn).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right _ (b n)))
  have hr := (hu _ hn).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left _ (a n)))
  exact (Nat.add_le_add hl hr).trans_eq (by rw [← mul_two,← pow_succ])

lemma pow (hf : Moderate f) (hg : Growth g) : Moderate (fun n => (f n)^(g n)) := by
  obtain ⟨a,ha,he⟩ := hf
  exact ⟨_,ha.mul hg,fun n hn => (Nat.pow_le_pow_left (he _ hn) _).trans_eq
    (pow_mul 2 (a n) (g n)).symm⟩

lemma factorial (hf : Growth f) : Moderate (fun n => (f n).factorial) := by
  obtain ⟨a,ha,h⟩ := (of_low hf).pow hf
  exact ⟨a,ha,fun n hn => (Nat.factorial_le_pow _).trans (h n hn)⟩

lemma height (hf : Growth f) (hg : Moderate g) : Moderate (fun n => Short.height (f n) (g n)) :=
  (factorial hf).mul ((hg.add (const 1)).pow hf)

lemma bound (hf : Growth f) (hg : Moderate g) : Moderate (fun n => Short.bound (f n) (g n)) :=
  ((const 1).add ((of_low hf).mul hg)).mul (height hf hg)

lemma shifted {l : ℕ → ℕ} (hf : Growth f) (hg : Moderate g) (hl : Moderate l) :
    Moderate (fun n => shiftedRange (f n) (g n) (l n)) :=
  hl.mul (((const 2).mul (((of_low hf).mul hg).add (const 1))).add (const 1) |>.pow hf)

lemma exp_bound (hf : Moderate f) : ∃ a : ℕ, ∀ n : ℕ, 2 ≤ n → f n ≤ 2^(n^a) := by
  obtain ⟨_,⟨a,ha⟩,h⟩ := hf
  exact ⟨a,fun n hn => (h n hn).trans (Nat.pow_le_pow_right (by decide) (ha n hn))⟩

end Moderate

variable (c : ℕ)
lemma rowLoss_low : Growth (fun n => rowLoss n c) :=
  ((Growth.base.mul (Growth.const 12)).mul (Growth.const c)).add (Growth.const 1)

lemma bits_low : Growth (fun n => dilationBits n c) := by
  have h := Growth.base
  have ht := (Growth.const 2000000).mul h
  have h2 := h.add h
  exact (Growth.const 1).add ((ht.add ht).add ((rowLoss_low c).add (h2.add h2)))

lemma rank_low : Growth (fun n => rank n c) :=
  ((Growth.base.mul ((Growth.const 2).mul (bits_low c))).add
    (Growth.base.mul (Growth.const 12))).pow c

lemma good_moderate : Moderate (fun n => goodRange n c) := by
  have h := Growth.base
  have i := Moderate.const 1
  have j := Moderate.const 2
  have d : Growth liftRank := h.pow 700000
  have r := Moderate.of_low d
  have k := rank_low c
  have side := Moderate.two k
  have m := Moderate.two (bits_low c)
  have b : Moderate liftSize := Moderate.two (h.pow 5000000)
  have a : Moderate liftTags := Moderate.two ((Growth.const 2000000).mul h)
  have w := (m.mul b).add b
  have det := Moderate.height d (w.add w)
  have carry := r.mul ((Moderate.bound d (w.add w)).mul b)
  have trans := r.mul ((r.mul (det.mul ((side.add side).add (side.add side)))).mul b)
  exact ((((j.mul carry).add i).pow d).mul a).mul (((j.mul (trans.add det)).add i).pow k)

lemma all_moderate : Moderate (fun n => allRange n c) := by
  have j := rowLoss_low c
  have k := Moderate.two Growth.base
  have r := good_moderate c
  have two := Moderate.const 2
  exact (((k.pow ((Growth.const 2).mul j)).mul k).mul (r.mul r)).mul
    (((two.mul (two.add (Moderate.two j))).add (Moderate.const 1)).pow (rank_low c))

lemma bi_moderate : Moderate (fun n => biRange n c) := by
  have r := rank_low c
  have L := all_moderate c
  have h := (Moderate.two Growth.base).mul ((L.mul L).mul L)
  have h' := ((Moderate.const 6).mul h).add (Moderate.const 3)
  exact Moderate.shifted r (Moderate.bound r (h'.mul (Moderate.const (3+3)))) L

lemma both_moderate : Moderate (fun n => bothRange n c) := by
  have r := rank_low c
  have L := bi_moderate c
  have h := (Moderate.const 2).mul ((L.mul L).pow (Growth.const 4))
  have h' := ((Moderate.const 6).mul h).add (Moderate.const 3)
  exact Moderate.shifted r (Moderate.bound r (h'.mul (Moderate.const 8))) L

lemma final_moderate : Moderate (fun n => finalRange n c) := by
  have r := rank_low c
  have h := Growth.base
  have L := both_moderate c
  have h₃ := (L.mul L).mul L
  have e := (Moderate.two h).mul ((Moderate.const (2*3+1)).pow r)
  have a := Moderate.two ((Growth.const 2000000).mul (h.mul (Growth.const 3)))
  exact a.mul ((h₃.mul h₃).mul e)

theorem uniform_bounds : ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → finalRank n c ≤ n^C ∧
    liftSize (n*3) ≤ 2^(n^C) ∧ finalRange n c ≤ 2^(n^C) := by
  have h := Growth.base.mul (Growth.const 3)
  obtain ⟨r,hr⟩ := (h.pow 700000).add (rank_low c)
  obtain ⟨b,hb⟩ := h.pow 5000000
  obtain ⟨a,ha⟩ := (final_moderate c).exp_bound
  refine ⟨r+b+a,?_⟩
  intro n hn
  have hp : 0 < n := by omega
  exact ⟨(hr n hn).trans (Nat.pow_le_pow_right hp (by omega)),
    Nat.pow_le_pow_right (by decide) ((hb n hn).trans (Nat.pow_le_pow_right hp (by omega))),
    (ha n hn).trans (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right hp (by omega)))⟩

#print axioms uniform_bounds

end Cyclic.Network.Dilation
end
