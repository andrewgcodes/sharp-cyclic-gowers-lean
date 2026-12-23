import OrdersFibreTable

/-! Uniform dyadic scale selection. Partition and decoder complexities
are paid for in the dimension exponent only. -/
noncomputable section
namespace Cyclic.Orders.Fibre
open Finset Gowers Gowers.Glue Counting
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false

variable {p d k r : ℕ} [NeZero p] {H : Type} [AddCommGroup H] [Fintype H]

variable {n a j C : ℕ} {D : Geometry} {T : Family}

def budget (r C : ℕ) := gain C ^ (r+1) + (r+2)
lemma budget_pos (r C : ℕ) : 1 ≤ budget r C := by unfold budget; omega

lemma budget_stage (hn : 2 ≤ n) (hd : d ≤ r) (C : ℕ) :
    stage C n (d+1) + (d+2) ≤ n * budget r C := by
  rw [budget,Nat.mul_add]
  exact Nat.add_le_add (stage_mono (Nat.succ_le_succ hd))
    ((Nat.add_le_add_right hd 2).trans (Nat.le_mul_of_pos_left _ (by omega)))

lemma error_floor (hn : 2 ≤ n) (hd : d ≤ r) (C : ℕ) :
    2^(d+1) * (bit (n*budget r C)/3) ≤ bit (stage C n (d+1)) / 2 := by
  have h := bit_mono (budget_stage hn hd C)
  rw [bit_add,bit_succ] at h
  have ha := mul_le_mul_of_nonneg_left h (show 0 ≤ (2:ℝ)^(d+1) by positivity)
  have he : (2:ℝ)^(d+1) * (bit (stage C n (d+1)) * (bit (d+1) / 2)) =
      bit (stage C n (d+1)) / 2 := by
    unfold bit
    field_simp
  rw [he] at ha
  rw [← mul_div_assoc]
  linarith only [ha,bit_pos (stage C n (d+1))]

lemma cost_bits (h : a ≤ j) (k : ℕ) :
    2^k * cost (2^j) (2^j) ((bit a)^2/(4*2^j)) ≤ (2:ℝ)^(k+(4*j+6)) := by
  rw [pow_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (scale_lip h)
  unfold cost readoutLip bit
  exact le_mul_of_one_le_left (by positivity) (by norm_num)

omit [NeZero p] in
lemma lift_arrays {D D' : DistFn p k → Prop} {m : ℕ} {L : ℝ} {G : X p k → ℝ}
    (ha : arrays D m L G) (hρ : ∀ ρ, D ρ → D' ρ) : arrays D' m L G := by
  obtain ⟨q,hl,hq,h⟩ := ha
  exact ⟨q,hl,fun a hh => hρ _ (hq a hh),h⟩

lemma scale_aux (hn : 2 ≤ n) {e : ℕ} (he : 1 ≤ e) (r b : ℕ) :
    let u := n^e
    let j := u^(b+1)
    let v := n^(e*(b+1)+(r+32))
    2 ≤ u ∧ u ≤ j ∧ (r+32)*j ≤ v := by
  have ht : n ≤ n^e := le_self_pow₀ (by omega) (by omega)
  refine ⟨hn.trans ht,le_self_pow₀ (by omega) (by omega),?_⟩
  rw [Nat.mul_comm,← pow_mul]
  exact enlarge hn _ _

def Local (r : ℕ) (T : Family) (A B : ℕ) :=
  ∀ n : ℕ, 2 ≤ n → ∃ P : ℕ, ∀ {p d : ℕ} [Fact (Nat.Prime p)],
    P ≤ p → 1 ≤ d → d ≤ r → ∀ {f : ZMod p → ℝ}, unit f →
    bit n ≤ energy (S (d := d+1) f) →
    ∃ G, RealTest T (n^B) G ∧ unit G ∧ bit (n*A) ≤ ip (S (d := d+1) f) G

theorem local_glue (hr : 1 ≤ r) (h : GeometryAt r D T) (ht : ProductAt r T) :
    ∃ A B : ℕ, 1 ≤ A ∧ 1 ≤ B ∧ Local r T A B := by
  obtain ⟨C,a,ha⟩ := sweep_table hr h
  obtain ⟨b,hb⟩ := h.partitions
  obtain ⟨c,hc⟩ := h.realizes
  let A := budget r C
  let e := a + A + 1
  let E := e*(b+1)+(r+32)
  refine ⟨A,E*c+1,budget_pos _ _,by omega,fun n hn => ?_⟩
  obtain ⟨P,hP⟩ := ha n hn
  refine ⟨P,?_⟩
  intro p d _ hp hd hrd f hf hs
  let u := n^e
  let j := u^(b+1)
  let v := n^E
  let γ := bit (n*A)
  let τ := γ^2 / (4*2^j)
  have hu : n^a ≤ u ∧ n*A+1 ≤ u ∧ 2 ≤ u := scale_first hn a A
  have hv : 2 ≤ u ∧ u ≤ j ∧ (r+32)*j ≤ v :=
    scale_aux hn (show 1 ≤ e by unfold e; omega) r b
  have huj := hv.2.1
  have hj : 2 ≤ j := hv.1.trans huj
  have hscale := hv.2.2
  rw [Nat.add_mul] at hscale
  have hrj : r ≤ r*j := Nat.le_mul_of_pos_right _ (by omega)
  have haj : n*A ≤ j := by have := hu.2.1; omega
  have hγ : 0 < γ := bit_pos _
  have hτ : 0 < τ := by unfold τ; positivity
  have hpart : Partitions (p := p) (k := d+1) (D u) (γ/2) (2^j) (2^j) := by
    have he : bit u ≤ γ/2 := (bit_mono hu.2.1).trans_eq (bit_succ _)
    have h0 : (2:ℝ)^(u^b) ≤ 2^j :=
      two_pow_real (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))
    intro ρ hρ
    obtain ⟨W,hw,hh,hl⟩ := hb (p := p) hd hrd hv.1 he ρ hρ
    refine ⟨W,hw.trans h0,hh,fun x y i => ?_⟩
    have hnn : 0 ≤ ρ x y := nonneg_of_mul_nonneg_right
      ((abs_nonneg _).trans (hl x y i)) (by positivity)
    exact (hl x y i).trans (mul_le_mul_of_nonneg_right h0 hnn)
  have hdsc := hP (p := p) hp hd hrd
  have ht' := budget_stage hn hrd C
  have hsm : γ ≤ bit (stage C n (d+1)) := bit_mono (by unfold A; omega)
  have hJ : 2^j * τ ≤ γ^2/4 := by unfold τ; field_simp; exact le_rfl
  obtain ⟨G,hG,harr,hi⟩ := glue (by omega : 1 ≤ n)
    (fun z hz => ax_mono (hdsc z hz).1 (fun _ hρ => h.mono hρ hu.1))
    (fun z hz => (hdsc z hz).2) hγ.le hsm hτ hJ hpart (by positivity) (by positivity)
    (show 0 < 8*j+11 by omega) (by positivity) (scale_width haj)
    (error_floor hn hrd C) hf hs
  have hL := (cost_bits haj (d+1)).trans (two_pow_real (show d+1+(4*j+6) ≤ v by omega))
  have hh := hc hd hrd (by omega : 2 ≤ v) (show 0 < 8*j+11 by omega) (by omega)
    (by unfold cost; positivity) hL hG
    (lift_arrays harr (fun _ hρ => h.mono hρ (by omega)))
  refine ⟨G,?_,hG,(bit_mono (by unfold A; omega : stage C n (d+1)+1 ≤ n*A)).trans hi⟩
  unfold v at hh
  rw [← pow_mul] at hh
  exact ht.mono hh (bound_pow hn (Nat.le_succ _))

#print axioms local_glue
end Cyclic.Orders.Fibre
end
