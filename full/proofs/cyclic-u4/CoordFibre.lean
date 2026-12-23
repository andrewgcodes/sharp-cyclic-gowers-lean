import CoordFibreScale

/-!
# The fibre descriptor at the exact thresholds used in analytic gluing
Using a bit parameter n, every graph test of exponent m consumes at most
512 n m bits of density. The exponent multiplying m in the output density
is fixed before the finite maximum of thresholds is taken.
-/
noncomputable section
namespace Cyclic.Coord.Fibre
open Gowers Glue Counting Finset
set_option autoImplicit false

variable {p k m n a b C : ℕ}

lemma Distance.mono [NeZero p] {ρ : DistFn p k} (h : Distance a ρ) (hab : a ≤ b) :
    Distance b ρ := by
  obtain ⟨d,hd,G,hG,q,hq,R,h1,h2,he⟩ := h
  have hh : ((2^a : ℕ) : ℝ) ≤ ((2^b : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) hab
  exact ⟨d,hd.trans hab,G,fun i j l => (hG i j l).trans hh,q,hq,R,h1,
    h2.trans (pow_le_pow_right₀ (by norm_num) hab),he⟩

def graphBits (n m : ℕ) := 512*n*m
def densityExp (C : ℕ) := 512*(C+1)
def complexityExp (C : ℕ) := 11 + (Nat.log 2 (512*maxGraph (densityExp C))+2)*C
def cutoff (C : ℕ) (t : ℕ → ℕ) (n : ℕ) :=
  (range (maxGraph (densityExp C)+1)).sup (fun m => t (graphBits n m))

lemma graph_bits (hn : 2 ≤ n) (hm : 1 ≤ m) :
    graphK (rate ((2:ℝ)^n) m) ≤ 2^graphBits n m := by
  have hnm : 1 ≤ n*m := Nat.mul_pos (by omega) hm
  rw [graphK,rate,one_div,div_inv_eq_mul,← pow_mul,← pow_succ',← pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  rw [graphBits,Nat.mul_assoc]
  omega

lemma complexity_bits (hn : 2 ≤ n) (hm : m ≤ maxGraph (densityExp C)) :
    bound (graphBits n m ^ C) ≤ n ^ complexityExp C := by
  let w := 512*maxGraph (densityExp C)
  have hw : 512*m ≤ n^(Nat.log 2 w + 1) := by
    exact (Nat.mul_le_mul_left 512 hm).trans
      ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) w).le.trans (Nat.pow_le_pow_left hn _))
  have hq : graphBits n m ≤ n^(Nat.log 2 w + 2) := by
    rw [pow_succ,graphBits,Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ hw
  have h1 : 1 ≤ (n^(Nat.log 2 w + 2))^C :=
    Nat.one_le_pow _ _ (pow_pos (by omega) _)
  have h2 : 2048 ≤ n^11 := (show 2048 ≤ 2^11 by decide).trans (Nat.pow_le_pow_left hn _)
  change 1024*(graphBits n m ^ C+1) ≤ n^(11+(Nat.log 2 w + 2)*C)
  rw [pow_add,pow_mul]
  apply le_trans _ (Nat.mul_le_mul_right _ h2)
  have hp := Nat.pow_le_pow_left hq C
  omega

lemma density_bits (n m C : ℕ) :
    graphBits n m * C ≤ n * (m * densityExp C) := by
  calc
    _ = n * (m * (512*C)) := by unfold graphBits; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_succ _)))

lemma density {U : Type} [Fintype U] [Nonempty U] (P : U → Prop)
    (h : size U / 2^(graphBits n m * C) ≤ num P) :
    rate ((2:ℝ)^n) (m*densityExp C) ≤ Cube.pr P := by
  rw [Cube.pr_num,le_div_iff₀ (size_pos U),rate,one_div_mul_eq_div,← pow_mul]
  exact le_trans (div_le_div_of_nonneg_left (size_nonneg _) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (density_bits n m C))) h

theorem descriptor_pos (h : Descent.Statement) :
    ∃ C c : ℕ, 1 ≤ C ∧ 1 ≤ c ∧ ∃ threshold : ℕ → ℕ,
      ∀ {n p d : ℕ} [NeZero p], 2 ≤ n → d ≤ 2 → Nat.Prime p → threshold n < p →
        Descriptor p d (2^n) C (Distance (n^c)) := by
  obtain ⟨A,t,hD⟩ := h
  refine ⟨densityExp A,complexityExp A,by unfold densityExp; omega,
    by unfold complexityExp; omega,cutoff A t,?_⟩
  intro n p d _ hn hd hp ht i m hm hmax S ξ g₀ hi he hc
  have hb : 2 ≤ graphBits n m := by
    have hnm : 1 ≤ n*m := Nat.mul_pos (by omega) hm
    rw [graphBits,Nat.mul_assoc]
    omega
  have ht' : t (graphBits n m) < p :=
    lt_of_le_of_lt (le_sup (f := fun j => t (graphBits n j))
      (mem_range.mpr (Nat.lt_succ_of_le hmax))) ht
  have hK : 0 < graphK (rate ((2:ℝ)^n) m) := by unfold graphK rate; positivity
  have hs := (div_le_div_of_nonneg_left (by positivity : 0 ≤ size (X p d)^4) hK
    (graph_bits hn hm)).trans hc
  obtain ⟨g,hg,hagree⟩ := hD hb (hd.trans hb) hp ht' S g₀ hs
  obtain ⟨ρ,hρ,hfib⟩ := distance hg i
  refine ⟨fun x => S x ∧ g₀ x = g x,ρ,fun _ h => h.1,density _ hagree,
    hρ.mono (complexity_bits hn hmax),?_⟩
  intro a ha y y'
  rw [cosine,cosine,← he,← he,ha.2]
  exact hfib a (by rw [← ha.2]; exact hi a) y y'

theorem descriptor (h : Descent.Statement) :
    ∃ C c : ℕ, ∃ threshold : ℕ → ℕ,
      ∀ {n p d : ℕ} [NeZero p], 2 ≤ n → d ≤ 2 → Nat.Prime p → threshold n < p →
        Descriptor p d (2^n) C (Distance (n^c)) := by
  obtain ⟨C,c,_,_,ht⟩ := descriptor_pos h
  exact ⟨C,c,ht⟩

#print axioms distance
#print axioms descriptor_pos
#print axioms descriptor
end Cyclic.Coord.Fibre
