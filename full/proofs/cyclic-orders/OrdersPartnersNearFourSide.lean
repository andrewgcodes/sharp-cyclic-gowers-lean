import OrdersPartnersNearFourTraining
import OrdersPartnersNearFourDisplace

noncomputable section
namespace Cyclic.Orders.NearFour.Kernel
open Finset
open scoped Classical BigOperators ComplexConjugate
set_option autoImplicit false


open Law
variable {ω ι τ σ α β : Type}
  [Fintype ω] [Fintype ι] [Fintype τ] [Fintype σ] [Fintype α] [Fintype β]
variable {G : Type} [AddCommGroup G] [Fintype G]
variable {q : ℝ} {n r : ℕ}

open Law.Side
variable (p : Law ω) (T : ω → τ) (Q R : ω → Law G) (N : Law G) (u : ω → Law σ)

def draw : Law (Side ω G σ) :=
  p.extend fun i => (R i).prod ((Q i).prod (N.prod (N.prod (u i))))

omit [AddCommGroup G] in
@[simp] lemma avg_draw (f : Side ω G σ → ℝ) :
    (draw p Q R N u).avg f =
      p.avg (fun i => (R i).avg fun s => (Q i).avg fun x =>
        N.avg fun n => N.avg fun m => (u i).avg fun z => f (i,s,x,n,m,z)) := by
  simp [draw]

def test (Q : ω → Law G) (N : Law G) := fun i => (Q i).conv N

def Sim (p : Law ω) (T : ω → τ) (S : ω → G) (R : ω → Law G) :=
  p.map (S ⊗ᵥ T) = p.experiment T R

omit [AddCommGroup G] in
lemma draw_total : (draw p Q R N u).map (request T) = p.experiment T R := by
  apply avg_ext
  intro f
  simp [request,pair,Side.total,origin]

omit [AddCommGroup G] in
lemma draw_tape : (draw p Q R N u).map (tape ⊗ᵥ (T ∘ origin)) = p.experiment T u := by
  apply avg_ext
  intro f
  simp [pair,tape,origin]

omit [AddCommGroup G] in
lemma draw_noise :
    (draw p Q R N u).map noiseA = N ∧ (draw p Q R N u).map noiseB = N := by
  constructor <;> apply avg_ext <;> intro f <;> simp [noiseA,noiseB]

def idealB (a : Side ω G σ) : G := Side.total a + noiseB a

lemma draw_ideal :
    (draw p Q R N u).map ((idealB ⊗ᵥ recA ⊗ᵥ tape) ⊗ᵥ (T ∘ origin)) =
      p.experiment T (test R N ⋈ᵏ test Q N ⋈ᵏ u) := by
  apply avg_ext
  intro f
  simp only [avg_map,avg_draw,recA,idealB,first,Side.total,noiseA,noiseB,tape,
    origin,pair,Function.comp_apply,avg_experiment,together,avg_prod,test,avg_conv]
  apply p.avg_congr
  intro i _
  apply (R i).avg_congr
  intro s _
  rw [avg_swap N (Q i)]
  apply (Q i).avg_congr
  intro x _
  rw [avg_swap N N]

omit [AddCommGroup G] in
lemma draw_first : (draw p Q R N u).kernel first
    (((origin ⊗ᵥ tape) ⊗ᵥ Side.total) ⊗ᵥ request T)
    ((fun a : (ω × σ) × G => Q a.1.1) ∘ Prod.fst) := by
  rw [kernel_iff]
  intro f
  simp only [avg_draw,pair,request,first,tape,origin,Side.total,Function.comp_apply,avg_const]
  apply avg_congr
  intro i _
  apply avg_congr
  intro s _
  rw [avg_swap (Q i) (u i)]

lemma sim_info {S : ω → G} (h : Sim p T S R) :
    p.info N S T = p.kH T (test R N) - N.H := by
  rw [info_cond]
  have e : (p.prod N).map (observe S ⊗ᵥ (T ∘ Prod.fst)) = p.experiment T (test R N) := by
    apply avg_ext
    intro f
    have hh := congrArg (fun l : Law (G × τ) => l.avg fun z => N.avg fun n => f (z.1+n,z.2)) h
    simpa only [avg_map,pair,avg_experiment,avg_prod,observe,test,avg_conv,
      Function.comp_apply] using hh
  rw [p.kH_eq T _ e]

lemma sim_kI {S : ω → G} (h : Sim p T S R) :
    p.kI T (test R N) ≤ p.info N S T := by
  rw [sim_info p T R N h,kI]
  apply sub_le_sub_left
  apply le_avg
  intro i _
  rw [test,conv_comm]
  exact sub_nonneg.mp (N.cost_nonneg _)

lemma sim_cost {S : ω → G} (h : Sim p T S R) :
    p.avg (fun i => N.cost (R i)) ≤ p.info N S T := by
  rw [sim_info p T R N h]
  simp only [cost,avg_sub,avg_const,conv_comm N]
  exact sub_le_sub (sub_nonneg.mp (p.kI_nonneg T (test R N))) le_rfl

def RegularSide (q : ℝ) (Q R : ω → Law G) :=
  ∀ i (f : G → G → ℝ), (∀ x y, |f x y| ≤ 3*q) →
    |(Q i).avg (fun x => (R i).avg fun s => f x (s-x)) -
      (Q i).avg (fun x => (R i).avg fun s => f x s)| ≤ 1/q

lemma bounded_avg {P : Law ι} {f : ι → ℝ} {b : ℝ} (h : ∀ i, |f i| ≤ b) :
    |P.avg f| ≤ b := (avg_abs_le _ _).trans (P.avg_of_le fun i _ => h i)

lemma draw_close (h : RegularSide q Q R) :
    Close ((draw p Q R N u).map (recB ⊗ᵥ recA ⊗ᵥ tape ⊗ᵥ (T ∘ origin)))
      ((draw p Q R N u).map (idealB ⊗ᵥ recA ⊗ᵥ tape ⊗ᵥ (T ∘ origin))) q := by
  intro f hf
  simp only [avg_map,avg_draw,pair,recB,second,recA,idealB,first,Side.total,noiseB,noiseA,
    origin,tape,Function.comp_apply,← avg_sub]
  apply bounded_avg
  intro i
  simp only [avg_sub]
  rw [avg_swap (R i) (Q i),avg_swap (R i) (Q i)]
  exact h i (fun x y => N.avg fun a => N.avg fun b => (u i).avg fun z =>
    f (y+b,x+a,z,T i)) (fun _ _ => bounded_avg fun _ => bounded_avg fun _ =>
      bounded_avg fun _ => hf _)

lemma draw_training (h : RegularSide q Q R) (hq : 16 ≤ q)
    (hg : Real.log (Fintype.card G) ≤ q) :
    let w := draw p Q R N u
    w.CMI recA recB (tape ⊗ᵥ (T ∘ origin)) ≤ drop p T (test Q N) (test R N) u + 4/q := by
  intro w
  let U : Side ω G σ → σ × τ := tape ⊗ᵥ (T ∘ origin)
  have h1 := draw_close p T Q R N u h
  have h2 : Close (w.map (recB ⊗ᵥ U)) (w.map (idealB ⊗ᵥ U)) q := by
    have ht := h1.map (fun x => (x.1,x.2.2))
    rw [Law.map_map,Law.map_map] at ht
    exact ht
  have hl : 1 ≤ q := by linarith
  have hm := Close.cond_le recB U idealB U h2 hl hg
  have hn := Close.cond_le (p := w) (p' := w) idealB (recA ⊗ᵥ U) recB (recA ⊗ᵥ U) h1.symm hl hg
  have he : w.CMI recA idealB U = drop p T (test Q N) (test R N) u :=
    exact_drop _ _ _ _ _ _ _ _ _ _ (draw_ideal p T Q R N u)
  change w.CMI recA recB U ≤ _
  rw [CMI_swap,CMI_as_drop,← he,CMI_swap,CMI_as_drop]
  linarith only [hm,hn,show 4/q = 2/q+2/q by ring]

#print axioms draw_training

end Cyclic.Orders.NearFour.Kernel
end
