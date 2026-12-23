import OrdersLayersNearFourDefs
import OrdersPeel

/-! Each axis is processed once against the actual current input.
When comparing outputs, coordinates not yet processed must still
agree. In the final comparison that set is empty. -/
noncomputable section
namespace Cyclic.Orders.NearFour.Sweep
open Gowers Gowers.Glue
open Sharp (eps)
set_option autoImplicit false
variable {p k b t n A C : ℕ} {D : Geometry}

def Reads (q : List (Frame p k)) (L : ℝ) (g : X p k → ℝ) : Prop :=
  ∀ x y δ, 0 ≤ δ → near δ q x y →
    (∀ j, j ∉ q.map Frame.i → x j = y j) → |g x-g y| ≤ L*δ

lemma Reads.nil (g : X p k → ℝ) (L : ℝ) (hl : 0 ≤ L) : Reads [] L g := by
  intro x y δ hδ _ h
  have he : x = y := funext fun j => h j (by simp)
  rw [he,sub_self,abs_zero]
  exact mul_nonneg hl hδ

lemma Reads.cons {q : List (Frame p k)} {g h : X p k → ℝ} {a : Frame p k}
    {L M : ℝ} (hg : Reads q L g) (hL : 1 ≤ L) (hs : Stable a M g h) :
    Reads (a::q) (M*(1+L)) h := by
  intro x y δ hδ hd he
  rw [near] at hd
  have hc (l : Fin a.T) : |g (replace a l x)-g (replace a l y)| ≤ L*δ := by
    refine hg _ _ _ hδ (hd.2 l).2 ?_
    intro j hj
    by_cases hji : j = a.i
    · simp [replace,hji]
    simp only [replace,Function.update_of_ne hji]
    exact he j (by simp [hji,hj])
  have hh := hs x y δ (L*δ) hδ (mul_nonneg (zero_le_one.trans hL) hδ)
    hd.1 (fun l => (hd.2 l).1) hc
  rwa [mul_assoc,add_mul,one_mul]

lemma Reads.mono {q : List (Frame p k)} {g : X p k → ℝ} {L M : ℝ}
    (h : Reads q L g) (hle : L ≤ M) : Reads q M g :=
  fun x y δ hd hq he => (h x y δ hd hq he).trans (mul_le_mul_of_nonneg_right hle hd)

lemma cost_cons (hn : 1 ≤ n) :
    (2:ℝ)^(A*n)*(1+2^(C*n)) ≤ 2^((A+C+1)*n) := by
  have h : (1:ℝ) ≤ 2^(C*n) := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (2:ℝ)^(A*n)*(2^(C*n)+2^(C*n)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left h _) (by positivity)
    _ = (2:ℝ)^(A*n+C*n+1) := by rw [pow_succ,pow_add]; ring
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by rw [add_mul,add_mul,one_mul];omega)

def AtDepth (b : ℕ) (D : Geometry) (A m C : ℕ) : Prop :=
  ∀ t : ℕ, 2 ≤ t → ∃ R : ℕ, ∀ {p d : ℕ} [Fact (Nat.Prime p)], R ≤ p → 1 ≤ d → d ≤ 2 →
    ∀ (f : ZMod p → ℝ), unit f → eps (A*t^b) ≤ energy (S (d := d+1) f) →
    ∀ I : List (Fin (d+1)), I.length ≤ m →
    ∃ (q : List (Frame p (d+1))) (g : X p (d+1) → ℝ), q.map Frame.i = I ∧
      (∀ a ∈ q, D t C a.ρ ∧ 0 < a.T ∧ a.T ≤ 2^(C*t^(2*b+1))) ∧
      unit g ∧ Reads q ((2:ℝ)^(C*t^b)) g ∧ eps (C*t^b) ≤ ip (S f) g

theorem iterate (hm : MonotoneGeometry D) (h : Advance b D)
    (A : ℕ) (hA : 1 ≤ A) (m : ℕ) : ∃ C, A ≤ C ∧ AtDepth b D A m C := by
  induction m with
  | zero =>
    refine ⟨A,le_rfl,?_⟩
    intro t _
    refine ⟨0,?_⟩
    intro p d _ _ _ _ f hf he I hi
    have hh : I = [] := List.length_eq_zero_iff.mp (by omega)
    exact ⟨[],S f,hh.symm,by simp,S_unit hf,Reads.nil _ _ (by positivity),
      he.trans_eq (ip_self _).symm⟩
  | succ m ih =>
    obtain ⟨C,hC,step⟩ := ih
    obtain ⟨J,hJ,next⟩ := h C (hA.trans hC)
    refine ⟨J+C+1,by omega,?_⟩
    intro t ht
    obtain ⟨P,hP⟩ := step t ht
    obtain ⟨Q,hQ⟩ := next t ht
    refine ⟨max P Q,?_⟩
    intro p d hp hbig hd hd' f hf he I hi
    have mono {K : ℕ} (hk : K ≤ J+C+1) (a : Frame p (d+1))
        (ha : D t K a.ρ ∧ 0 < a.T ∧ a.T ≤ 2^(K*t^(2*b+1))) :
        D t (J+C+1) a.ρ ∧ 0 < a.T ∧ a.T ≤ 2^((J+C+1)*t^(2*b+1)) :=
      ⟨hm ha.1 hk,ha.2.1,ha.2.2.trans (Nat.pow_le_pow_right (by decide)
        (Nat.mul_le_mul_right _ hk))⟩
    cases I with
    | nil =>
      refine ⟨[],S f,rfl,by simp,S_unit hf,Reads.nil _ _ (by positivity),?_⟩
      rw [ip_self]
      exact (eps_le (Nat.mul_le_mul_right _ (by omega))).trans he
    | cons i I =>
      obtain ⟨q,g,hq,hgood,hg,hr,hg'⟩ :=
        hP ((le_max_left _ _).trans hbig) hd hd' f hf he I (by simpa using hi)
      obtain ⟨a,w,hi',ha,ht',hT,hw,hs,hw'⟩ :=
        hQ ((le_max_right _ _).trans hbig) hd hd' f g hf hg hg' i
      refine ⟨a::q,w,by simp [hi',hq],?_,hw,?_,?_⟩
      · intro u hu
        rcases List.mem_cons.mp hu with rfl|hmem
        · exact mono (K := J) (by omega) _ ⟨ha,ht',hT⟩
        exact mono (K := C) (by omega) _ (hgood _ hmem)
      · exact (hr.cons (one_le_pow₀ (by norm_num)) hs).mono
          (cost_cons (Nat.one_le_pow _ _ (by omega)))
      exact (eps_le (Nat.mul_le_mul_right _ (by omega))).trans hw'

theorem glued (hm : MonotoneGeometry D) (h : Advance b D) : Glued b D := by
  intro A hA
  obtain ⟨C,hC,sweep⟩ := iterate (D := D) (b := b) hm h A hA 3
  refine ⟨C,hA.trans hC,?_⟩
  intro t ht
  obtain ⟨P,hP⟩ := sweep t ht
  refine ⟨P,?_⟩
  intro p d hp hbig hd hd' f hf he
  obtain ⟨q,g,hq,hgood,hg,hr,hg'⟩ := hP hbig hd hd' f hf he
    (List.finRange (d+1)) (by rw [List.length_finRange]; omega)
  have hl : q.length = d+1 := by simpa using congrArg List.length hq
  refine ⟨g,hg,⟨q,hl,hgood,?_⟩,hg'⟩
  intro x y δ hδ hnear
  exact hr x y δ hδ hnear (fun j hj => (hj (by rw [hq];simp)).elim)

#print axioms iterate
#print axioms glued
end Cyclic.Orders.NearFour.Sweep
end
