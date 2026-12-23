import OrdersLowerFlagDefs
import OrdersGowersNearFourPredict
import OrdersReturnNearFourStack

/-! Predictor characters are appended only to the active list. Every
argument of the original tensor is pulled back along the same prefix
projection, which is contractive for the sup norm. -/
noncomputable section
namespace Cyclic.Orders.Flag
open NearFour NearFour.Exact Gowers
open Sharp (eps)
open scoped Classical BigOperators
set_option autoImplicit false

namespace Local
variable {p m d r k n N : ℕ} [NeZero p] {γ : Fin m → ZMod p} {χ : Fin d → ZMod p}
  {Z : ZMod p → Vec m} {f : ZMod p → ℂ} {T : Tensor r m}
  {s : X p r} {E : X p r → Prop} {ξ : X p r → ZMod p}

def initial (m k : ℕ) : Vec (m+k) →ₗ[ℝ] Vec m where
  toFun x i := x (i.castAdd k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma initial_bound (x : Vec (m+k)) : ‖initial m k x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm x (i.castAdd k)

def enlarged (T : Tensor r m) (k : ℕ) : Tensor r (m+k) :=
  let P := initial m k
  let U : (Vec m →ₗ[ℝ] ℝ) →ₗ[ℝ] (Vec (m+k) →ₗ[ℝ] ℝ) :=
    { toFun V := V.comp P
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  U.compMultilinearMap (T.compLinearMap fun _ => P)

lemma packet_enlarge (hh : Packet n f γ χ Z T s E ξ) (hn : n ≤ N)
    {Y : ZMod p → Vec (m+k)} (hy : Lifts N Y) (he : ∀ x i, Y x (i.castAdd k) = Z x i) :
    ∃ γ' : Fin (m+k) → ZMod p, Packet N f γ' χ Y (enlarged T k) s E ξ := by
  choose β hb using hy.character
  let γ' := Fin.append γ (fun i : Fin k => β (i.natAdd m))
  have ha (i : Fin m) : γ' (i.castAdd k) = γ i := Fin.append_left ..
  have hed (h : X p r) : (fun i => initial m k (edge Y (s i) (h i))) =
      (fun i => edge Z (s i) (h i)) := by
    funext i j
    change Y _ (j.castAdd k) - Y _ (j.castAdd k) = Z _ j - Z _ j
    rw [he,he]
  refine ⟨γ',hy,?_,?_,?_,(eps_le hn).trans hh.popular,
    fun h hE => (eps_le hn).trans (hh.heavy h hE),?_⟩
  · intro x i
    cases i using Fin.addCases with
    | left i =>
      rw [he,ha]
      exact hh.char x i
    | right i =>
      obtain ⟨z,hz⟩ := hb (i.natAdd m) x
      refine ⟨z,?_⟩
      rw [hz,show γ' (i.natAdd m) = β (i.natAdd m) from Fin.append_right ..]
      ring
  · obtain ⟨i,hi⟩ := hh.clock
    exact ⟨i.castAdd k,(ha i).trans hi⟩
  · intro z σ
    apply LinearMap.ext
    intro l
    change T ((fun i => initial m k (z i)) ∘ σ) (initial m k l) =
      T (fun i => initial m k (z i)) (initial m k l)
    rw [hh.symm]
  intro h hE y l v hl hv
  have hc : Congruent γ y (initial m k l) := fun i => by
    simpa only [ha] using! hl (i.castAdd k)
  obtain ⟨a,h₁⟩ := hh.tracks h hE y (initial m k l) v hc hv
  refine ⟨a,?_⟩
  change |((ξ h).val:ℝ)*y.val/p - T (fun i => initial m k (edge Y (s i) (h i)))
    (initial m k l) - a| ≤ _
  rw [hed]
  exact h₁.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num) hn)
    (max_le_max (initial_bound l) le_rfl) (le_trans (norm_nonneg _) (le_max_left _ _))
    (by positivity))

end Local

theorem augment (r : ℕ) : Augment r := by
  intro A hA
  obtain ⟨C,_,hp⟩ := stable_grid A hA
  refine ⟨A+C,by omega,?_⟩
  intro t ht
  obtain ⟨R,hR⟩ := hp (t^2) (ht.trans (Nat.le_self_pow (by decide) _))
  refine ⟨R,?_⟩
  intro p m d _ hp f γ χ Z T s E ξ hh
  obtain ⟨k,Y,hY,hs,he⟩ := hR hp Z hh.lifts
  have h₁ := Nat.mul_le_mul_right (t^2) (show C ≤ A+C by omega)
  have h₂ := Nat.mul_le_mul_right (t^2) (show A ≤ A+C by omega)
  obtain ⟨γ',hγ⟩ := Local.packet_enlarge hh h₂ (PairProof.lift_up hY h₁) he
  exact ⟨_,γ',Y,_,hγ,PairProof.stable_up hs h₁⟩

#print axioms augment
end Cyclic.Orders.Flag
end
