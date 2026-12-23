import OrdersOrderedNearFourSpectrum
import OrdersApexNearFourTorsion

noncomputable section
namespace Cyclic.Orders.NearFour
open Sharp (eps)
open Finset
open Cube (len pr)
open scoped Classical BigOperators
set_option autoImplicit false
variable {p n a c r s d : ℕ} {V G : Type}

namespace Torsion
open scoped Pointwise
open U3Network (integral uniform uniform_on uniform_self loss width)
variable [AddCommGroup G] [Fintype G] {H : Type} [AddCommGroup H]

omit [Fintype G] in
def vertical (π : G →+ H) (Ω : Finset (Dual G)) : AddSubgroup G :=
  π.ker ⊓ ⨅ i : ↥Ω, null i.val

omit [Fintype G] in
theorem vertical_mem {π : G →+ H} {Ω : Finset (Dual G)} {x : G} :
    x ∈ vertical π Ω ↔ π x = 0 ∧ ∀ θ ∈ Ω, θ x = 1 := by
  rw [vertical,AddSubgroup.mem_inf,AddMonoidHom.mem_ker,AddSubgroup.mem_iInf]
  exact and_congr_right fun _ => ⟨fun h θ hθ => h ⟨θ,hθ⟩,fun h i => h _ i.property⟩

theorem arc (T : Finset G) (Ω : Finset (Dual G))
    (h : ∀ θ ∈ Ω, ∀ x ∈ T, ‖θ x - 1‖ ≤ 1/2) :
    len T * len Ω ≤ 4 * (Fintype.card G : ℝ) := by
  rcases T.eq_empty_or_nonempty with rfl | ht
  · simp [len]
  let P := uniform T ht
  have hb (θ) (hθ : θ ∈ Ω) : 1/2 ≤ ‖coeff P θ‖ := by
    have he : coeff P θ - 1 = ∑ x, (P.mass x:ℂ) * (θ x - 1) := by
      simp only [coeff,integral,mul_sub,mul_one,sum_sub_distrib,← Complex.ofReal_sum,
        P.total,Complex.ofReal_one]
    have hm : ‖coeff P θ-1‖ ≤ 1/2 := by
      rw [he]
      apply (norm_sum_le _ _).trans
      apply le_trans _ (P.avg_of_le (f := fun x => ‖θ x - 1‖)
        (fun x hx => h θ hθ x (uniform_on ht x hx)))
      unfold Law.avg
      exact le_of_eq (sum_congr rfl (fun x _ => by
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (P.nn _)]))
    have hu := norm_sub_norm_le (1:ℂ) (coeff P θ)
    rw [norm_one,norm_sub_rev] at hu
    linarith
  have he : len Ω * (1/2:ℝ)^2 ≤ ∑ θ, ‖coeff (uniform T ht) θ‖^2 := by
    calc
      _ = ∑ _ ∈ Ω, (1/2:ℝ)^2 := by rw [sum_const,nsmul_eq_mul];rfl
      _ ≤ ∑ θ ∈ Ω, ‖coeff (uniform T ht) θ‖^2 :=
        sum_le_sum (fun θ hθ => pow_le_pow_left₀ (by norm_num) (hb θ hθ) 2)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  rw [parseval,uniform_self,← div_eq_mul_inv,le_div_iff₀ (Cube.len_pos ht)] at he
  linarith

theorem vertical_arc (π : G →+ H) (S : Finset G) (hs : S.Nonempty)
    (hi : Set.InjOn π (S : Set G)) (Ω : Finset (Dual G))
    (h : ∀ θ ∈ Ω, ∀ x ∈ S, ∀ y ∈ S, ‖θ (x-y) - 1‖ ≤ 1/32) :
    (Nat.card (vertical π Ω) : ℝ)*len S * len Ω ≤ 4 * Fintype.card G := by
  obtain ⟨o,ho⟩ := hs
  let J := vertical π Ω
  let g := fun z : J × G => z.1.val + (z.2-o)
  let T := (univ ×ˢ S).image g
  have hinj : Set.InjOn g (↑((univ : Finset ↥J) ×ˢ S) : Set (↥J × G)) := by
    rintro ⟨u,x⟩ hx ⟨v,y⟩ hy e
    have he := congrArg π e
    simp only [g,map_add,map_sub,(vertical_mem.mp u.property).1,(vertical_mem.mp v.property).1,
      zero_add,sub_left_inj] at he
    have hxy : x = y := hi (mem_product.mp hx).2 (mem_product.mp hy).2 he
    subst y
    exact Prod.ext (Subtype.ext (add_right_cancel e)) rfl
  have ht : len T = (Nat.card J : ℝ)*len S := by
    unfold T
    rw [len,card_image_of_injOn hinj,card_product,card_univ,Nat.card_eq_fintype_card,Nat.cast_mul]
    rfl
  rw [← ht]
  apply arc
  intro θ hθ t ht'
  obtain ⟨⟨u,x⟩,ht,rfl⟩ := mem_image.mp ht'
  simp only [g,AddChar.map_add_eq_mul,(vertical_mem.mp u.property).2 _ hθ,one_mul]
  exact (h θ hθ x (mem_product.mp ht).2 o ho).trans (by norm_num)

def specCost (a : ℕ) := 2 + width a + loss a

theorem spectrum_patch (π : G →+ H) (hn : 2 ≤ n) (A : Finset G) (ha : A.Nonempty)
    (hd : len (A+A) ≤ (2:ℝ)^(a*n) * len A) (hi : Set.InjOn π (A : Set G)) :
    ∃ S ⊆ A, len A / 2^(loss a*n) ≤ len S ∧ ∃ Ω : Finset (Dual G),
      Nat.card (vertical π Ω) ≤ 2^(specCost a*n^2) ∧
      ∀ θ ∈ Ω, ∀ x ∈ S, ∀ y ∈ S, ‖θ (x-y) - 1‖ ≤ 1/32 := by
  obtain ⟨X,t,S,ht,hu,hs,hS,hc,he⟩ := U3Network.select_law (a := a) hn ha hd
  let Ω := spectrum (U3Network.copies X t)
  have hΩ := spectrum_size X ha ht he
  have h (θ) (hθ : θ ∈ Ω) (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      ‖θ (x-y) - 1‖ ≤ 1/32 := short_phase _ hθ (hc _ hx _ hy)
  refine ⟨S,hs,hS,Ω,?_,h⟩
  have hA := Cube.len_pos ha
  have hne : S.Nonempty := card_pos.mp (Nat.cast_pos.mp
    ((div_pos hA (by positivity : 0 < (2:ℝ)^(loss a*n))).trans_le hS))
  let K := (Nat.card (vertical π Ω) : ℝ)
  have hk : 0 ≤ K := Nat.cast_nonneg _
  have hv := vertical_arc π S hne (hi.mono hs) Ω h
  have h' := U3.Lifts.count_loss (by positivity : 0 < (Fintype.card G:ℝ))
    (by positivity) (mul_nonneg hk (Cube.len_nonneg _)) hΩ hv
  have hh := (mul_le_mul_of_nonneg_left hS hk).trans h'
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hh
  have h1 : K ≤ 4*((2:ℝ)^(t+1)*2^(loss a*n)) := by
    apply le_of_mul_le_mul_right _ hA
    exact hh.trans_eq (by ring)
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_pow,Nat.cast_ofNat]
  apply h1.trans
  rw [← pow_add]
  apply U3.Lifts.four_bound
  have h2 : n ≤ n^2 := Nat.le_self_pow (by decide) n
  have h3 := Nat.mul_le_mul_left (loss a) h2
  unfold specCost
  rw [add_mul,add_mul]
  omega

end Torsion
end Cyclic.Orders.NearFour
end
