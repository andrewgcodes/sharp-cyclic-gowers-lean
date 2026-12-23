import OrdersLayersFlagDefs
import OrdersDenomGridFlagBlocks
import OrdersLayersExactFourBlocks
import OrdersPeel

/-! Apply the skew test to each allowed pattern of slots. The
distinguished slot must always come from a small block. The other
slots are independently either fixed edges or small blocks. -/
noncomputable section
namespace Cyclic.Orders.Flag.Assembly
open NearFour Finset Function
open NearFour.Exact.Cubic (Turns Blocks)
open scoped Classical BigOperators
set_option autoImplicit false
variable {m r M q : ℕ} {δ : ℝ} {T : Tensor r m} {small : Vec m → Prop}
  {v p : Fin r → Vec m} {l : Vec m}

def slotLinear (T : Tensor r m) (z : Fin r → Vec m) (j : Fin r) (l : Vec m) :
    Vec m →ₗ[ℝ] ℝ where
  toFun u := T (update z j u) l
  map_add' x y := by rw [T.map_update_add,LinearMap.add_apply]
  map_smul' c x := by rw [T.map_update_smul,LinearMap.smul_apply];rfl

lemma linear (q : ℕ) (T : Tensor r m) (i : Fin r) (l : Vec m) (z : Fin r → Vec m)
    (j : Fin r) :
    ∃ L : Vec m →ₗ[ℝ] ℝ, ∀ u, (q:ℝ)*skew T i l (update z j u i) (update z j u) = L u := by
  by_cases h : j = i
  · subst j
    refine ⟨(q:ℝ) • (slotLinear T z i l - T (update z i l)),fun u => ?_⟩
    simp only [skew,update_self,update_idem,LinearMap.smul_apply,LinearMap.sub_apply,smul_eq_mul]
    rfl
  refine ⟨(q:ℝ) • (slotLinear T (update z i (z i)) j l -
    slotLinear T (update z i l) j (z i)),fun u => ?_⟩
  rw [skew,update_of_ne (Ne.symm h),update_comm h,update_comm h]
  rfl

def Controls (T : Tensor r m) (q : ℕ) (δ : ℝ) (small : Vec m → Prop)
    (l : Vec m) (v : Fin r → Vec m) : Prop :=
  ∀ i x z, small x → (∀ j, z j = v j ∨ small (z j)) →
    Turns δ ((q:ℝ) * skew T i l x z)

def mix (I : Word r) (p v : Fin r → Vec m) (j : Fin r) := if j ∈ I then p j else v j

theorem expand (hd : 0 ≤ δ) (hM : 1 ≤ M) (hp : ∀ j, Blocks small M (p j))
    (h : Controls T q δ small l v) (i : Fin r) (I : Word r) :
    Turns ((M:ℝ)^r * δ) ((q:ℝ) * skew T i l (p i) (mix I p v)) := by
  let allowed := fun j (x : Vec m) => (j ≠ i ∧ x = v j) ∨ small x
  let B := fun z : Fin r → Vec m => (q:ℝ) * skew T i l (z i) z
  have htest (z : Fin r → Vec m) (hz : ∀ j, allowed j (z j)) : Turns δ (B z) := by
    refine h i (z i) z ((hz i).resolve_left (fun he => he.1 rfl)) ?_
    exact fun j => (hz j).imp_left And.right
  let z := update (mix I p v) i (p i)
  have hsplit (j : Fin r) : Blocks (allowed j) M (z j) := by
    by_cases h1 : j = i ∨ j ∈ I
    · have he : z j = p j := by
        rcases h1 with rfl|h1
        · exact update_self _ _ _
        by_cases hj : j=i
        · subst j; exact update_self _ _ _
        simp only [z,update_of_ne hj,mix,if_pos h1]
      rw [he]
      obtain ⟨m,hm,u,hu,hs⟩ := hp j
      exact ⟨m,hm,u,fun a => Or.inr (hu a),hs⟩
    push Not at h1
    have he : z j = v j := by simp only [z,update_of_ne h1.1,mix,if_neg h1.2]
    rw [he]
    exact ⟨1,hM,fun _ => v j,fun _ => Or.inl ⟨h1.1,rfl⟩,by simp⟩
  have hh : Turns ((M:ℝ)^r*δ) (B z) :=
    blocks_error hd hM allowed B (linear q T i l) htest z hsplit
  simpa only [B,z,update_self,skew,update_idem] using hh

lemma scale_first (T : Tensor r m) (i : Fin r) (l x : Vec m) (z : Fin r → Vec m) (a : ℝ) :
    skew T i (a • l) x z = a * skew T i l x z := by
  rw [skew,skew,map_smul,T.map_update_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,mul_sub]

lemma scaled {j : ℕ} {x : ℝ} (hj : j < r) (h : Turns δ x) :
    Turns (↑(Nat.factorial (r+1))*δ) (coeff j * (Nat.factorial (r+1):ℝ)*x) := by
  obtain ⟨z,hz⟩ := coeff_integer hj
  obtain ⟨n,hn⟩ := h
  refine ⟨z*n,?_⟩
  rw [Int.cast_mul,← hz,mul_comm (coeff j),← mul_sub,abs_mul,abs_mul,Nat.abs_cast]
  exact mul_le_mul (mul_le_of_le_one_right (Nat.cast_nonneg _) (coeff_abs _)) hn
    (abs_nonneg _) (Nat.cast_nonneg _)

lemma finite_sum {ι : Type} (S : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ S, Turns δ (f i)) :
    Turns ((S.card:ℝ)*δ) (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Turns]
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha,Nat.cast_succ,add_mul,one_mul,add_comm _ δ,sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

def cost (r M : ℕ) (δ : ℝ) : ℝ :=
  r * (2^r * ((Nat.factorial (r+1):ℝ) * ((M:ℝ)^r * δ)))

theorem error (hd : 0 ≤ δ) (hM : 1 ≤ M) (hp : ∀ j, Blocks small M (p j))
    (h : Controls T q δ small l v) :
    Turns (cost r M δ)
      (∑ i, ∑ I ∈ (univ.erase i).powerset, coeff I.card *
        skew T i (((Nat.factorial (r+1)*q:ℕ):ℝ) • l) (p i) (mix I p v)) := by
  apply NearFour.Exact.Cubic.Turns.sum
  intro i
  let S := (univ.erase i).powerset
  have hcard : (S.card:ℝ) ≤ 2^r := by
    exact_mod_cast (show S.card ≤ 2^r by
      rw [show S = (univ.erase i).powerset from rfl,card_powerset]
      exact Nat.pow_le_pow_right (by decide) (by simp))
  refine NearFour.Exact.Cubic.Turns.mono (finite_sum S _ ?_)
    (mul_le_mul_of_nonneg_right hcard (by positivity))
  intro I hI
  have hi : I.card < r := by
    have hh := card_le_card (mem_powerset.mp hI)
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at hh
    have := i.isLt
    omega
  rw [scale_first,Nat.cast_mul,mul_assoc (Nat.factorial (r+1):ℝ) (q:ℝ),← mul_assoc (coeff I.card)]
  exact scaled hi (expand hd hM hp h i I)

#print axioms expand
#print axioms error
end Cyclic.Orders.Flag.Assembly
end
