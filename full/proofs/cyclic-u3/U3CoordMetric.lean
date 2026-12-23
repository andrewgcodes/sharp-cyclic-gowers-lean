import U3CoordDefs

/-! The chain metric charges a simultaneous step by its sup norm in either
orientation. Its short displacements have dimension-free coordinate bounds. -/
noncomputable section
namespace Cyclic.U3.H
open Coord
set_option autoImplicit false
variable {d : ℕ} {x y : H d} {A L : ℝ} {F : H d → ℂ}

lemma norm_le {r : ℝ} (h : 0 ≤ r) (hs : ∀ i, |x.s i| ≤ r)
    (ht : ∀ i, |x.t i| ≤ r) (hz : ∀ i, |x.z i| ≤ r) : ‖x‖ ≤ r := by
  simp only [norm_def,max_le_iff,pi_norm_le_iff_of_nonneg h,Real.norm_eq_abs]
  exact ⟨hs,ht,hz⟩

lemma pack_inj {x y : H d} (h : pack x = pack y) : x = y := by simpa using congrArg read h

@[simp] lemma pack_one : pack (1 : H d) = 0 := by
  funext i; revert i
  refine keys ?_
  intro a i
  rw [pack_key]
  fin_cases a <;> rfl

@[simp] lemma read_zero : read (0 : Vec (3*d)) = 1 := rfl

@[simp] lemma norm_pack (x : H d) : ‖pack x‖ = ‖x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg x.nonneg).mpr ?_) ?_
  · refine keys ?_
    intro a i
    rw [pack_key,Real.norm_eq_abs]
    fin_cases a
    · exact x.abs_s i
    · exact x.abs_t i
    · exact x.abs_z i
  apply norm_le (norm_nonneg _)
  · intro i; simpa [get] using abs_coord_le x.pack (key 0 i)
  · intro i; simpa [get] using abs_coord_le x.pack (key 1 i)
  · intro i; simpa [get] using abs_coord_le x.pack (key 2 i)

@[simp] lemma norm_read (u : Vec (3*d)) : ‖read u‖ = ‖u‖ := by
  simpa using (norm_pack (read u)).symm

@[simp] lemma pack_mul (x y : H d) : pack (x*y) = (model d).mul x.pack y.pack := by
  change _ = join _ _
  simp [join]

@[simp] lemma read_mul (x y : Vec (3*d)) : read ((model d).mul x y) = read x * read y :=
  read_pack _

@[simp] lemma pack_inv (x : H d) : pack x⁻¹ = (model d).inv x.pack := by
  symm
  apply Model.inv_unique
  rw [← pack_mul,mul_inv_cancel,pack_one]

@[simp] lemma read_inv (x : Vec (3*d)) : read ((model d).inv x) = (read x)⁻¹ := by
  apply pack_inj
  simp

@[simp] lemma pack_pow (x : H d) (n : ℕ) : pack (x^n) = (model d).pow x.pack n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,pack_mul,ih,Model.pow_succ]

@[simp] lemma integral_pack (x : H d) : integral x.pack ↔ x.Lattice := by
  rw [integral_iff,read_pack]

lemma equiv_pack (x y : H d) : (model d).EquivMod x.pack y.pack ↔ x.EquivMod y := by
  rw [Model.EquivMod,← pack_inv,← pack_mul,integral_pack,EquivMod]

lemma equiv_read {u v : Vec (3*d)} :
    (read u).EquivMod (read v) ↔ (model d).EquivMod u v := by
  rw [← equiv_pack,pack_read,pack_read]

lemma Lattice.inv (h : x.Lattice) : x⁻¹.Lattice := by
  rw [← integral_pack,pack_inv]
  exact (model d).inv_integral ((integral_pack _).mpr h)

lemma Lattice.one : (1 : H d).Lattice := ⟨integral_zero,integral_zero,integral_zero⟩

lemma Lattice.pow (h : x.Lattice) (n : ℕ) : (x^n).Lattice := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma equiv_iff : x.EquivMod y ↔ ∃ b, b.Lattice ∧ x*b = y :=
  ⟨fun h => ⟨_,h,mul_inv_cancel_left _ _⟩, by
    rintro ⟨b,hb,rfl⟩
    simpa only [EquivMod,inv_mul_cancel_left]⟩

@[refl] lemma EquivMod.refl (x : H d) : x.EquivMod x := (equiv_pack _ _).mp (.refl _)
@[symm] lemma EquivMod.symm (h : x.EquivMod y) : y.EquivMod x :=
  (equiv_pack _ _).mp ((equiv_pack _ _).mpr h).symm
lemma EquivMod.trans {z : H d} (h : x.EquivMod y) (h' : y.EquivMod z) : x.EquivMod z :=
  (equiv_pack _ _).mp (((equiv_pack _ _).mpr h).trans ((equiv_pack _ _).mpr h'))
lemma EquivMod.mul_left (h : x.EquivMod y) (z : H d) : (z*x).EquivMod (z*y) := by
  obtain ⟨b,hb,rfl⟩ := equiv_iff.mp h
  exact equiv_iff.mpr ⟨b,hb,mul_assoc _ _ _⟩

lemma equiv_mul (x : H d) (h : y.Lattice) : x.EquivMod (x*y) := equiv_iff.mpr ⟨_,h,rfl⟩

lemma EquivMod.s (h : x.EquivMod y) (i : Fin d) : ∃ n : ℤ, y.s i - x.s i = n := by
  obtain ⟨b,hb,rfl⟩ := equiv_iff.mp h
  simpa using hb.1 i
lemma EquivMod.t (h : x.EquivMod y) (i : Fin d) : ∃ n : ℤ, y.t i - x.t i = n := by
  obtain ⟨b,hb,rfl⟩ := equiv_iff.mp h
  simpa using hb.2.1 i
lemma EquivMod.z (h : x.EquivMod y) (i : Fin d) :
    ∃ n : ℤ, y.z i - x.z i - x.t i*(y.s i-x.s i) = n := by
  obtain ⟨b,hb,rfl⟩ := equiv_iff.mp h
  obtain ⟨n,hn⟩ := hb.2.2 i
  exact ⟨n,by simp only [mul_z,mul_s,Pi.add_apply,Pi.mul_apply,hn]; ring⟩

lemma dist_nonneg (x y : H d) : 0 ≤ x.dist y := (model d).dist_nonneg _ _
lemma dist_comm (x y : H d) : x.dist y = y.dist x := (model d).dist_symm _ _
lemma dist_triangle (x y z : H d) : x.dist z ≤ x.dist y + y.dist z :=
  (model d).dist_triangle _ _ _
@[simp] lemma dist_self (x : H d) : x.dist x = 0 := (model d).dist_self _
lemma dist_eq_zero_iff (x y : H d) : x.dist y = 0 ↔ x.EquivMod y :=
  ((model d).dist_eq_zero_iff _ _).trans (equiv_pack x y)
lemma EquivMod.dist (h : x.EquivMod y) : x.dist y = 0 := (dist_eq_zero_iff x y).mpr h
lemma dist_congr {u v : H d} (h : x.EquivMod u) (k : y.EquivMod v) : x.dist y = u.dist v :=
  (model d).dist_congr ((equiv_pack _ _).mpr h) ((equiv_pack _ _).mpr k)
lemma dist_step (b x : H d) : x.dist (b*x) ≤ ‖b‖ := by
  rw [dist,pack_mul,← norm_pack b]
  exact (model d).dist_step _ _
lemma dist_displacement (x y : H d) : x.dist y ≤ ‖y*x⁻¹‖ := by
  simpa using dist_step (y*x⁻¹) x

private lemma step_bound (b x : H d) (hb : ‖b‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    ‖(b*x).pack - x.pack‖ ≤ 3*‖b‖ ∧ ‖(b⁻¹*x).pack - x.pack‖ ≤ 3*‖b‖ := by
  have h0 := b.nonneg
  have h3 : ‖b‖ ≤ 3*‖b‖ := by linarith
  have hmul (i : Fin d) : |b.t i * x.s i| ≤ ‖b‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((x.abs_s i).trans hx)).trans (b.abs_t i)
  have hs (i : Fin d) : |b.t i * b.s i| ≤ ‖b‖ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((b.abs_s i).trans hb)).trans (b.abs_t i)
  constructor <;> apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr <;> refine keys ?_ <;>
    intro a i <;> rw [Pi.sub_apply,pack_key,pack_key,Real.norm_eq_abs] <;> fin_cases a
  · simpa [get] using (b.abs_s i).trans h3
  · simpa [get] using (b.abs_t i).trans h3
  · simp only [get,mul_z,Pi.add_apply,Pi.mul_apply]
    rw [show b.z i + x.z i + b.t i*x.s i - x.z i = b.z i+b.t i*x.s i by ring]
    exact (abs_add_le _ _).trans (by linarith [b.abs_z i,hmul i])
  · simpa [get] using (b.abs_s i).trans h3
  · simpa [get] using (b.abs_t i).trans h3
  · simp only [get,mul_z,inv_z,inv_t,Pi.add_apply,Pi.mul_apply,Pi.neg_apply,abs_le]
    have ht := abs_le.mp (hmul i)
    have hz := abs_le.mp (b.abs_z i)
    have hu := abs_le.mp (hs i)
    constructor <;> linarith

lemma steps (d : ℕ) : (model d).StepBound 3 := by
  refine ⟨by norm_num,fun b x hb hx => ?_,fun b x hb hx => ?_⟩
  · simpa only [norm_read,pack_mul,pack_read] using
      (step_bound (read b) (read x) (by simpa) (by simpa)).1
  · simpa only [norm_read,pack_mul,pack_inv,pack_read] using
      (step_bound (read b) (read x) (by simpa) (by simpa)).2

theorem displacement (h : 3 * x.dist y < 1) :
    ∃ b : H d, (b*x).EquivMod y ∧ ‖b‖ ≤ 3 * x.dist y := by
  obtain ⟨u,hu,hle⟩ := (steps d).displacement (x := x.pack) (y := y.pack) h
  refine ⟨read u,?_,by rw [norm_read]; exact hle⟩
  rw [← equiv_pack,pack_mul,pack_read]
  exact hu

theorem decoder_of_steps (hL : 0 ≤ L) (ha : ∀ x, ‖F x‖ ≤ A) (hi : Invariant F)
    (hs : ∀ b x, ‖F (b*x)-F x‖ ≤ L*‖b‖) : Decoder A L F := by
  have he : (model d).Decoder A L (fun x => F (read x)) := by
    refine (model d).decoder_of_steps hL (fun x => ha _) ?_ ?_
    · intro x b hb
      simp only [read_mul]
      exact hi _ _ ((integral_iff _).mp hb)
    · intro b x
      simpa only [read_mul,norm_read] using hs (read b) (read x)
  exact ⟨ha,fun x y => by simpa only [read_pack] using! he.2 x.pack y.pack⟩

lemma Decoder.eq (h : Decoder A L F) (he : x.EquivMod y) : F x = F y := by
  have hh := h.2 x y
  simp [he.dist] at hh
  exact sub_eq_zero.mp hh

lemma Decoder.invariant (h : Decoder A L F) : Invariant F :=
  fun _ _ hb => (h.eq (equiv_mul _ hb)).symm

lemma Decoder.step (h : Decoder A L F) (hL : 0 ≤ L) (b x : H d) :
    ‖F (b*x)-F x‖ ≤ L*‖b‖ := by
  rw [norm_sub_rev]
  exact (h.2 _ _).trans (mul_le_mul_of_nonneg_left (dist_step b x) hL)

lemma Decoder.mono {A' L' : ℝ} (h : Decoder A L F) (ha : A ≤ A') (hl : L ≤ L') :
    Decoder A' L' F := ⟨fun x => (h.1 x).trans ha,fun x y =>
      (h.2 x y).trans (mul_le_mul_of_nonneg_right hl (dist_nonneg _ _))⟩

theorem extend_decoder {ι : Type} (p : ι → H d) (f : ι → ℂ) (hL : 0 ≤ L)
    (ha : ∀ i, ‖f i‖ ≤ 1) (hf : ∀ i j, ‖f i - f j‖ ≤ L * (p i).dist (p j)) :
    ∃ F, Decoder 1 (Real.sqrt 2 * L) F ∧ ∀ i, F (p i) = f i := by
  obtain ⟨u,hu,he⟩ := (model d).extend_decoder (fun i => (p i).pack) f hL ha hf
  exact ⟨fun x => u x.pack,⟨fun x => hu.1 _,fun x y => hu.2 _ _⟩,he⟩

#print axioms steps
#print axioms displacement
#print axioms decoder_of_steps
#print axioms extend_decoder
end Cyclic.U3.H
