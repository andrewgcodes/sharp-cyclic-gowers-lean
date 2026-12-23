import SharpControlSparseDegree

/-!
# Degree drop in translated coordinates

For functions in the active variable, Drop n k means degree at most
k−n, including exact vanishing when n exceeds k. The estimates are
stable under multiplying by regular coordinate functions.
-/
noncomputable section
namespace Cyclic.Sharp.Transfer
open Coord
set_option autoImplicit false
variable {d r n k l : ℕ} {f g : Vec r → ℝ} {G : Model d}
  {p q q' : Vec r → Vec d}

structure Drop (n k : ℕ) (f : Vec r → ℝ) : Prop where
  degree : Degree (k-n) f
  vanish : k < n → ∀ u, f u = 0

namespace Drop

lemma zero : Drop (r := r) n k (fun _ => 0) := ⟨.const _ _,fun _ _ => rfl⟩

lemma const {c : ℝ} (h : k < n → c = 0) : Drop (r := r) n k (fun _ => c) :=
  ⟨.const _ _,fun e _ => h e⟩

lemma mono (h : k ≤ l) (hf : Drop n k f) : Drop n l f :=
  ⟨.mono (Nat.sub_le_sub_right h n) hf.degree,fun e => hf.vanish (h.trans_lt e)⟩

lemma regular (hf : Drop n k f) : Degree k f :=
  .mono (Nat.sub_le _ _) hf.degree

lemma add (hf : Drop n k f) (hg : Drop n k g) : Drop n k (fun u => f u + g u) :=
  ⟨.add hf.degree hg.degree,fun h u => by simp only [hf.vanish h u,hg.vanish h u,add_zero]⟩

lemma scale (hf : Drop n k f) (a : ℝ) : Drop n k (fun u => a*f u) :=
  ⟨hf.degree.scale a,fun h u => by simp only [hf.vanish h u,mul_zero]⟩

lemma sub (hf : Drop n k f) (hg : Drop n k g) : Drop n k (fun u => f u - g u) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

lemma mul_right (hf : Drop n k f) (hg : Degree l g) : Drop n (k+l) (fun u => f u * g u) := by
  by_cases h : k < n
  · simp only [hf.vanish h,zero_mul]; exact .zero
  exact ⟨.mono (by omega) (hf.degree.mul hg),by omega⟩

lemma mul_left (hf : Degree k f) (hg : Drop n l g) : Drop n (k+l) (fun u => f u * g u) := by
  simpa only [Nat.add_comm l k,mul_comm] using hg.mul_right hf

end Drop

def Reg (G : Model d) (p : Vec r → Vec d) := ∀ i, Degree (G.w i) (fun u => p u i)
def Drops (G : Model d) (n : ℕ) (p : Vec r → Vec d) := ∀ i, Drop n (G.w i) (fun u => p u i)

lemma Drops.reg (h : Drops G n p) : Reg G p := fun i => (h i).regular

lemma Reg.const (G : Model d) (x : Vec d) : Reg (r := r) G (fun _ => x) :=
  fun _ => .const _ _

lemma Reg.mul (hp : Reg G p) (hq : Reg G q) : Reg G (fun u => G.mul (p u) (q u)) :=
  (grading r).prod (G := G) (p := p) (q := q) hp hq

lemma Reg.inv (hp : Reg G p) : Reg G (fun u => G.inv (p u)) :=
  (grading r).inv (G := G) (p := p) hp

lemma Reg.cross {b} (hp : Reg G p) (hq : Reg G q) (hb : Cross G.w k b) :
    Degree k (fun u => b (p u) (q u)) :=
  (grading r).cross (G := G) (p := p) (q := q) hb hp hq

lemma Weighted.drop {b} (hb : Weighted G.w k b) (hp : Drops G n p) :
    Drop n k (fun u => b (p u)) := by
  induction hb with
  | zero => exact .zero
  | coord i => exact hp i
  | add _ _ ih ig => exact ih.add ig
  | scale c _ ih => exact ih.scale c
  | mul _ _ ih ig => exact ih.mul_right ig.regular
  | mono h _ ih => exact ih.mono h

lemma drop_cross {b} (hb : Cross G.w k b) (hp : Drops G n p) (hq : Reg G q) :
    Drop n k (fun u => b (p u) (q u)) := by
  induction hb with
  | zero => exact .zero
  | pair i j => exact (hp i).mul_right (hq j)
  | left i _ ih => exact .mul_left (hp.reg i) ih
  | right i _ ih => exact .mul_left (hq i) ih
  | scale c _ ih => exact ih.scale c
  | add _ _ ih ig => exact ih.add ig
  | mono h _ ih => exact ih.mono h

lemma drop_change {b} (hb : Cross G.w k b) (hp : Reg G p) (hq : Reg G q)
    (hq' : Reg G q') (hd : Drops G n (fun u => q u - q' u)) :
    Drop n k (fun u => b (p u) (q u) - b (p u) (q' u)) := by
  induction hb with
  | zero => simp only [sub_zero];exact .zero
  | pair i j =>
    simp only [← mul_sub]
    exact .mul_left (hp i) (hd j)
  | left i _ ih =>
    simp only [← mul_sub]
    exact .mul_left (hp i) ih
  | right i h ih =>
    have h1 := Drop.mul_left (hq i) ih
    have h2 := (hd i).mul_right (hp.cross hq' h)
    convert h1.add h2 using 1
    funext u
    simp only [Pi.sub_apply]; ring
  | add _ _ ih ig => simp only [add_sub_add_comm];exact ih.add ig
  | scale c _ ih => simp only [← mul_sub];exact ih.scale c
  | mono h _ ih => exact ih.mono h

lemma drop_quotient (hq : Reg G q) (hq' : Reg G q')
    (hd : Drops G n (fun u => q u - q' u)) :
    Drops G n (fun u => G.mul (G.inv (q' u)) (q u)) := by
  intro i
  have h := drop_change (G.law i) hq'.inv hq hq' hd
  convert (hd i).add h using 1
  funext u
  simp only [Model.inv_mul,Pi.zero_apply,Pi.sub_apply]
  ring

#print axioms drop_cross
#print axioms drop_change
#print axioms drop_quotient
end Cyclic.Sharp.Transfer
