import PartnersRankObserved
import PartnersInput

noncomputable section
open Finset
open scoped Classical Pointwise
namespace Cyclic.Partners.Rank
open Counting Cube Denom.Exact
set_option autoImplicit false

def IndividualAt (a c : ℕ) : Prop :=
  ∀ {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
    {n L : ℕ} {K : ℝ}, 2 ≤ n → 1 ≤ L → L ≤ n → 2 ≤ K → K ≤ 2^L →
    ∀ f : H → V, len (defects f) ≤ K^a → len (values f) ≤ 2^n →
    ∃ (U : Fin (c*L) → V) (z : H → Fin (c*L) → ℤ) (t : H → V),
      (∀ x i, (z x i).natAbs ≤ 2^(n^c)) ∧ len (values t) ≤ K^c ∧
      len (defects z) ≤ K^c ∧ ∀ x, f x = ev U (z x) + t x


def CommonAt (C : ℕ) : Prop :=
  ∀ {H V : Type} [AddCommGroup V] [AddCommGroup H] [Fintype H] [Module ℚ V]
    {n d e : ℕ} {K : ℝ}, 2 ≤ n → 2 ≤ K → d ≤ n → e ≤ n →
    ∀ (B : H → H → V) (F : Finset (H → V)) (A : Finset V),
    A.card ≤ 2^n → (∀ a x, B a x ∈ A) → len F ≤ K →
    (∀ a b, ∃ p ∈ F, len (values (B a + B b - B (a+b) - p)) ≤ K) →
    (∀ a, ∃ (U : Fin d → V) (b : H → Network.Vec d) (t : H → V),
      (∀ x, Network.Small (2^n) (b x)) ∧ len (values t) ≤ K ∧ ∀ x, B a x = ev U (b x) + t x) →
    (∀ p ∈ F, ∃ (G : Fin e → V) (f : H → Network.Vec e) (t : H → V),
      (∀ x, Network.Small (2^n) (f x)) ∧ len (values t) ≤ K ∧ len (defects f) ≤ K ∧
        ∀ x, p x = ev G (f x) + t x) →
    ∃ (S : H → Prop) (T : H → Network.Vec e) (k : ℕ) (W : Fin k → V) (L : Finset V),
      size H / K^2 ≤ num S ∧ (∀ x, Network.Small (2^n) (T x)) ∧ len (defects T) ≤ K ∧
      len (values T + values T) ≤ len (values T) * K ∧
      k ≤ 100000*(1+d)^2 ∧ L.card ≤ 2^(n^C) ∧
      ∀ a, S a → ∃ (P : Fin e → V) (u w : H → V), (∀ j, P j ∈ L) ∧
        len (values u) ≤ K^5 ∧ ∀ x, Network.Box (2^(n^C)) W (w x) ∧
          B a x = ev P (T x) + w x + u x

open Network.Compare
open Network (Vec Small)
variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {n L a b c d e k r m : ℕ} {K : ℝ} {B : H → H → V}
  {F : Finset (H → V)} {A : Finset V}


def radius (b n : ℕ) := n + b*n + n^b
def loss (a b : ℕ) := (a+b+1)*5
def enlarged (a b e n : ℕ) :=
  radius b n + 100000*(1+radius b n)^2 + (radius b n)^e + n * loss a b
def generators (a b c : ℕ) :=
  100000*(1+b)^2 + 20*(b+1)*b + b*(c*loss a b)

lemma count_bound (hl : 1 ≤ L) (hk : k ≤ 100000*(1+b*L)^2) :
    rankCount (b*L) k c (L * loss a b) ≤ generators a b c * L^2 := by
  have h : 1+b*L ≤ (1+b)*L := by rw [add_mul,one_mul]; omega
  have h' : b*L+1 ≤ (b+1)*L := by rw [add_mul,one_mul]; omega
  have ht := hk.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))
  have hs := Nat.mul_le_mul_right (b*L) (Nat.mul_le_mul_left 20 h')
  apply (Nat.add_le_add_right (Nat.add_le_add ht hs)
    (b*L * (c*(L*loss a b)))).trans_eq
  unfold generators
  ring

lemma individual_at (hm : Mixed) (a : ℕ) : ∃ b, IndividualAt a b := individual hm a

theorem get_common (hi : IndividualAt a b) (hc : CommonAt e)
    (hn : 2 ≤ n) (hl : 1 ≤ L) (hln : L ≤ n) (hk : 2 ≤ K) (hkl : K ≤ 2^L)
    (ha : A.card ≤ 2^n) (hF : len F ≤ K^a) (hB : ∀ i x, B i x ∈ A)
    (hf : ∀ f ∈ F, values f ⊆ A) (hbd : ∀ i, len (defects (B i)) ≤ K^a)
    (hfd : ∀ p ∈ F, len (defects p) ≤ K^a) (hrow : Available (K^a) B F) :
    ∃ (S : H → Prop) (T : H → Vec (b*L)) (k : ℕ) (W : Fin k → V)
      (D : Finset V) (P : H → Map (b*L) V),
      Given (enlarged a b e n) (K^(loss a b)) B S T P W ∧
      k ≤ 100000*(1+b*L)^2 ∧ size H/K^(loss a b) ≤ num S ∧
      D.card ≤ 2^(enlarged a b e n) ∧ ∀ x, S x → BoundedColumns D (P x) := by
  have hA : len A ≤ 2^n := by unfold len; exact_mod_cast ha
  have hn' : n ≤ radius b n := by unfold radius; omega
  have hd : b*L ≤ radius b n := (Nat.mul_le_mul_left b hln).trans (by unfold radius; omega)
  have hb : n^b ≤ radius b n := Nat.le_add_left _ _
  have hk' := one_le_two.trans hk
  have h₀ : K ≤ K^(a+b+1) := pow_ge hk (by omega)
  have h₁ := pow_le_pow_right₀ hk' (show a ≤ a+b+1 by omega)
  have h₂ := pow_le_pow_right₀ hk' (show b ≤ a+b+1 by omega)
  have hcoord (f : H → V) (hdef : len (defects f) ≤ K^a) (hval : values f ⊆ A) :
      ∃ (U : Fin (b*L) → V) (z : H → Vec (b*L)) (t : H → V),
        (∀ x, Small (2^(radius b n)) (z x)) ∧ len (values t) ≤ K^(a+b+1) ∧
          len (defects z) ≤ K^(a+b+1) ∧ ∀ x, f x = ev U (z x) + t x := by
    obtain ⟨U,z,t,hz,ht,hz',he⟩ := hi hn hl hln hk hkl f hdef ((len_mono hval).trans hA)
    exact ⟨U,z,t,fun x i => (hz x i).trans (Nat.pow_le_pow_right (by decide) hb),
      ht.trans h₂,hz'.trans h₂,he⟩
  obtain ⟨S,T,k,W,D,hS,hT,hdef,_,hW,hD,hcov⟩ := hc (hn.trans hn') (hk.trans h₀) hd hd B F A
    (ha.trans (Nat.pow_le_pow_right (by decide) hn')) hB (hF.trans h₁)
    (enlarge_available hrow h₁) (fun i => by
      obtain ⟨U,z,t,hz,ht,_,he⟩ := hcoord (B i) (hbd i) (image_subset_iff.mpr (fun _ _ => hB _ _))
      exact ⟨U,z,t,hz,ht,he⟩) (fun p hp => hcoord p (hfd p hp) (hf p hp))
  have hw : radius b n ≤ enlarged a b e n := by unfold enlarged; omega
  have hw' : (radius b n)^e ≤ enlarged a b e n := by unfold enlarged; omega
  have h₃ : K^(a+b+1) ≤ K^(loss a b) := pow_le_pow_right₀ hk'
    (by unfold loss; omega)
  rw [← pow_mul] at hcov hS
  obtain ⟨P,hP,hobs⟩ := from_columns hcov
  have hK : 0 < K := by linarith
  refine ⟨S,T,k,W,D,P,⟨hn.trans (hn'.trans hw),hk.trans (h₀.trans h₃),hd.trans hw,
    fun x i => (hT x i).trans (Nat.pow_le_pow_right (by decide) hw),
    rational_doubling (hdef.trans h₃),fun i h => (hobs i h).mono hw' le_rfl⟩,hW,?_,
    hD.trans (Nat.pow_le_pow_right (by decide) hw'),hP⟩
  exact (div_le_div_of_nonneg_left (size_nonneg _) (by positivity : 0 < K^((a+b+1)*2))
    (pow_le_pow_right₀ hk' (by unfold loss; omega))).trans hS

#print axioms count_bound
#print axioms get_common

end Cyclic.Partners.Rank
end
