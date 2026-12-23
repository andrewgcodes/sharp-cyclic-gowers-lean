import OrdersDropMetricLastQuad

noncomputable section
namespace Cyclic.Orders.Drop.Metric.Last
open Finset Sharp Cube Ordered Coefficients Denom.Exact
open scoped Classical BigOperators
set_option autoImplicit false
open Short Network.RankBound

variable {H V : Type} [AddCommGroup H] [Fintype H] [AddCommGroup V] [Module ℚ V]
  {n t d e L l : ℕ} {S : H → Prop} {f : H → V} {B : Balls V}
  {P : Fin e → V} {A : Finset V}

def init (L : ℕ) := L+(L+1)*(L+L)
def start (L : ℕ) := init L + Single.budget (init L) + Single.budget (init L)*(L+L)
def density := Single.loss*2
def length (R : ℕ) := 10*R+3
def space (R : ℕ) := R + (length R)^100 * length R + (3*(length R)^100+2)
def agreement := extendCost*(12*density)

lemma init_ge (_hL : 2 ≤ L) : L+L ≤ init L := by
  have hh := Nat.le_mul_of_pos_left (L+L) (Nat.succ_pos L)
  exact hh.trans (Nat.le_add_left _ _)

lemma start_ge (hL : 2 ≤ L) : L ≤ start L := by
  have := init_ge hL
  unfold start
  omega

lemma density_ge : 1 ≤ density := by unfold density Single.loss; decide
lemma agree_ge : 1 ≤ agreement := by unfold agreement extendCost; have := density_ge; omega

lemma initial (hn : 2 ≤ n) (hl : n ≤ L) (he : e ≤ L) (ha : A.card ≤ 2^(L+1))
    (hp : ∀ i, P i ∈ A) (hx : ∀ x, f x ∈ A) (hf : Palette (combined B t L P) n f) :
    ∃ (S : H → Prop) (d : ℕ) (U : Fin d → V) (v : H → X d),
      eps (density*n) ≤ pr S ∧ d ≤ start L ∧ (∀ i, U i ∈ A) ∧
      (∀ x, SmallVec (2^(start L)) (v x)) ∧
      (∀ x, S x → B.near (start L*t) (f x - read U (v x))) ∧
      eps (12*(density*n)) ≤ pr
        (Coefficients.quad (Thick B (start L*t) (RBox (start L) P)) S f) := by
  have hL := hn.trans hl
  have hb := init_ge hL
  have hsym : symbols (fun _ => True) f ≤ 2^(init L) := by
    unfold symbols
    exact (card_le_card (image_subset_iff.mpr fun x _ => hx x)).trans
      (ha.trans (Nat.pow_le_pow_right (by decide) (show L+1 ≤ init L by omega)))
  have hE (x : V) (h : (combined B t L P).near (n+n) x) :
      Thick B ((L+L)*t) (RBox (init L) P) x :=
    (from_combined h).mono (Nat.mul_le_mul_right _ (by omega)) (fun _ hh =>
      hh.mono ((Nat.mul_le_mul_left (L+1) (Nat.add_le_add hl hl)).trans (Nat.le_add_left _ _)))
  have hq (S : H → Prop) {j : ℕ} (hj : n ≤ j) (hs : eps j ≤ pr S) :
      eps (12*j) ≤ pr (Coefficients.quad (Thick B ((L+L)*t) (RBox (init L) P)) S f) :=
    (matched hf hn hj hs).trans (pr_mono fun _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,hE _ h.2.2.2.2⟩)
  have h₀ : eps n ≤ pr (fun _ : H => True) := by
    rw [pr_true]; exact (emono (Nat.zero_le n)).trans_eq (by simp [eps])
  obtain ⟨S,d,U,_,hs,hd,hu,hfit⟩ :=
    Single.fit B (fun _ => True) f P (show 2 ≤ 2*n by omega)
      (show 2*n ≤ init L by omega) (he.trans (by omega)) hsym
      ((emono (by omega)).trans (hq _ le_rfl h₀))
  rw [← mul_assoc] at hs
  have hds : d ≤ start L := hd.trans (by unfold start; omega)
  have hu' (i) : U i ∈ A := by
    rcases hu i with ⟨x,_,h⟩|⟨j,h⟩
    · rw [← h]; exact hx _
    · rw [← h]; exact hp _
  have hv (x : H) : ∃ w : X d, SmallVec (2^(start L)) w ∧
      (S x → B.near (start L*t) (f x - read U w)) := by
    by_cases hsx : S x
    · obtain ⟨y,hy,hh⟩ := hfit x hsx
      obtain ⟨w,hw,rfl⟩ := realize hy
      refine ⟨w,hw.bits_mono (by unfold start; omega),fun _ => B.mono ?_ hh⟩
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by unfold start; omega)
    · exact ⟨0,(standard _).mp (RBox.zero _ _),fun h => (hsx h).elim⟩
  choose v hv hh using hv
  refine ⟨S,d,U,v,hs,hds,hu',hv,hh,?_⟩
  have hj : n ≤ density*n := Nat.le_mul_of_pos_left _ density_ge
  refine (hq S hj hs).trans (pr_mono fun w h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,
    h.2.2.2.2.mono (Nat.mul_le_mul_right _ ?_) (fun _ h => h.mono ?_)⟩)
  · exact hb.trans (by unfold start; omega)
  · unfold start; omega

set_option maxHeartbeats 750000 in
lemma project_extend (hB : Lift.Stable B) (hn : 2 ≤ n)
    (hd : d ≤ L) {U : Fin d → V} (hp : ∀ i, U i ∈ A) (v : H → X d)
    (hv : ∀ x, SmallVec (2^L) (v x))
    (hh : ∀ x, S x → B.near (L*t) (f x - read U (v x)))
    (hq : eps (12*(density*n)) ≤ pr (Coefficients.quad (Thick B (L*t) (RBox L P)) S f)) :
    ∃ g : H → V, ShortX (space L) (agreement*n) g ∧
      (∀ x, Uses (space L) A (g x)) ∧ eps (agreement*n) ≤
        pr (fun x => Thick B (space L*t) (RBox (space L) P) (f x - g x)) := by
  let K := length L
  have hk : K = 10*L+3 := rfl
  have h100 : K ≤ K^100 := Nat.le_self_pow (by decide) _
  obtain ⟨π,hπ⟩ := Coefficients.project (t:=K*t) hB (show 2 ≤ K by omega)
    (hd.trans (by omega)) P (read U)
  have he : eps (12*(density*n)) ≤
      pr (Coefficients.quad (fun x => x = 0) S (fun x => π (v x))) := by
    refine hq.trans (pr_mono fun w h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,?_⟩)
    obtain ⟨h₁,h₂⟩ := quadruple v hv (read U) hh h
    rw [← map_add,← map_sub,← map_sub]
    exact (hπ _ (h₁.bits_mono (by omega))).2.2
      (h₂.mono (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega))
        (fun _ h => h.mono (by omega)))
  have hw (x) := hπ _ ((hv x).bits_mono (show L ≤ K by omega))
  obtain ⟨Y,hY,hy,hs⟩ := exactExtend (Nat.mul_pos (by decide) (Nat.mul_pos density_ge (show 0 < n by omega)))
    (fun x => π (v x)) (fun x => (hw x).1) he
  have hm : extendCost*(12*(density*n)) = agreement*n := by
    unfold agreement; simp only [mul_assoc]
  rw [hm] at hs hY
  have hl : K^100+K^100+1+K^100+1 ≤ space L := by
    change _ ≤ L + K^100*K + (3*K^100+2)
    omega
  refine ⟨fun x => read U (Y x),⟨d,hd.trans (by omega),Y,read U,hY,fun x => (hy x).bits_mono hl,
    fun x => rfl⟩,fun x => ⟨d,hd.trans (by omega),U,hp,?_⟩,hs.trans (pr_mono ?_)⟩
  · dsimp only
    rw [Network.RankBound.read,Fintype.linearCombination_apply]
    exact Short.box_eval ((hy x).bits_mono hl) U
  · rintro x ⟨hx,hy'⟩
    dsimp only
    rw [hy']
    obtain ⟨z,hz,he⟩ := (hw x).2.1
    refine ⟨z,hz.mono (by omega),?_⟩
    have aux := B.triangle (hh x hx) he
    rw [←add_sub_assoc,sub_add_sub_cancel,←mul_assoc (K^100),←add_mul] at aux
    exact B.mono (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) aux

end Cyclic.Orders.Drop.Metric.Last
end
