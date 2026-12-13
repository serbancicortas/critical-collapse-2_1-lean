module

public import CriticalCollapse.Proofs.ExtOwnerC.EnergyQuotients

@[expose] public section
namespace CriticalCollapse.ExtOwnerC
open Set

/-- Graph node P5IMP-DCONT, C1 outgoing flux step
: vertical squared flux is continuous in
both the base point and upper integration limit. -/
theorem vertical_flux_continuous {a b T : ℝ} (hab : a < b) (hT : 0 < T)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (Icc a b ×ˢ Icc 0 T)) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ t in 0..p.2, (g (p.1,t))^2) (Icc a b ×ˢ Icc 0 T) := by
  let u := fun s : ℝ => (projIcc a b hab.le s : ℝ)
  let v := fun t : ℝ => (projIcc 0 T hT.le t : ℝ)
  let P := fun p : ℝ × ℝ => (u p.1,v p.2)
  have hP : Continuous P := by dsimp [P,u,v]; fun_prop
  have hPmem (p : ℝ × ℝ) : P p ∈ Icc a b ×ˢ Icc 0 T :=
    ⟨(projIcc a b hab.le p.1).property,(projIcc 0 T hT.le p.2).property⟩
  have hPeq (p : ℝ × ℝ) (hp : p ∈ Icc a b ×ˢ Icc 0 T) : P p = p := by
    apply Prod.ext
    · exact congrArg Subtype.val (projIcc_of_mem hab.le hp.1)
    · exact congrArg Subtype.val (projIcc_of_mem hT.le hp.2)
  let G := fun p => g (P p)
  have hG : Continuous G := hg.comp_continuous hP hPmem
  let F := fun p : ℝ × ℝ => ∫ t in 0..p.2, (G (p.1,t))^2
  have hF : Continuous F := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × ℝ) t => (G (p.1,t))^2) (μ := MeasureTheory.volume)
    (by exact (hG.comp (by fun_prop)).pow 2) continuous_snd
  apply hF.continuousOn.congr
  intro p hp
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hp.2.1] at ht
  dsimp only [G]
  rw [hPeq (p.1,t) ⟨hp.1,ht.1,ht.2.trans hp.2.2⟩]

/-- Graph node P5IMP-DCONT, outgoing energy step of C1
: the flux-plus-bulk functional of a
continuous field is continuous before division, on the actual rectangle. -/
theorem outgoing_energy_continuous {a b T : ℝ} (hab : a < b) (hb : b < 0) (hT : 0 < T)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (Icc a b ×ˢ Icc 0 T)) :
    ContinuousOn (fun p : ℝ × ℝ =>
      (∫ t in 0..p.2, (g (p.1,t))^2)+
      (∫ s in p.1..b, ∫ t in 0..p.2, |s|⁻¹*(g (s,t))^2)) (Icc a b ×ˢ Icc 0 T) := by
  let u := fun s : ℝ => (projIcc a b hab.le s : ℝ)
  let v := fun t : ℝ => (projIcc 0 T hT.le t : ℝ)
  let P := fun p : ℝ × ℝ => (u p.1,v p.2)
  have hP : Continuous P := by dsimp [P,u,v]; fun_prop
  have hu : Continuous u := continuous_subtype_val.comp continuous_projIcc
  have hPmem (p : ℝ × ℝ) : P p ∈ Icc a b ×ˢ Icc 0 T :=
    ⟨(projIcc a b hab.le p.1).property,(projIcc 0 T hT.le p.2).property⟩
  have hPeq (p : ℝ × ℝ) (hp : p ∈ Icc a b ×ˢ Icc 0 T) : P p = p := by
    apply Prod.ext
    · exact congrArg Subtype.val (projIcc_of_mem hab.le hp.1)
    · exact congrArg Subtype.val (projIcc_of_mem hT.le hp.2)
  let G := fun p => g (P p)
  have hG : Continuous G := hg.comp_continuous hP hPmem
  let F := fun p : ℝ × ℝ => ∫ t in 0..p.2, (G (p.1,t))^2
  have hF : Continuous F := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun (p : ℝ × ℝ) t => (G (p.1,t))^2) (μ := MeasureTheory.volume)
    (by exact (hG.comp (by fun_prop)).pow 2) continuous_snd
  have hu0 (s : ℝ) : u s ≠ 0 := ne_of_lt ((projIcc a b hab.le s).property.2.trans_lt hb)
  have hB : Continuous (fun x : (ℝ × ℝ) × ℝ => |u x.2|⁻¹*F (x.2,x.1.2)) :=
    (((hu.comp continuous_snd).abs).inv₀ (fun x => abs_ne_zero.mpr (hu0 x.2))).mul
      (hF.comp (by fun_prop))
  have hTotal : Continuous (fun p : ℝ × ℝ => F p-(∫ s in b..p.1, |u s|⁻¹*F (s,p.2))) :=
    hF.sub (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × ℝ) s => |u s|⁻¹*F (s,p.2)) (μ := MeasureTheory.volume) hB continuous_fst)
  have hFeq (p : ℝ × ℝ) (hp : p ∈ Icc a b ×ˢ Icc 0 T) :
      F p = ∫ t in 0..p.2, (g (p.1,t))^2 := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hp.2.1] at ht
    dsimp only [G]
    rw [hPeq (p.1,t) ⟨hp.1,ht.1,ht.2.trans hp.2.2⟩]
  apply hTotal.continuousOn.congr
  intro p hp
  dsimp only
  rw [sub_eq_add_neg,← intervalIntegral.integral_symm,hFeq p hp]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hp.1.2] at hs
  have hs' : s ∈ Icc a b := ⟨hp.1.1.trans hs.1,hs.2⟩
  have he : u s = s := congrArg Subtype.val (projIcc_of_mem hab.le hs')
  dsimp only
  rw [he,hFeq (s,p.2) ⟨hs',hp.2⟩,intervalIntegral.integral_const_mul]

/-- Graph node P5IMP-DCONT, quantitative top-energy step of C1
: a qualitative bound |g(u,V)|<=M V
makes the normalized outgoing energy O(V). No V derivative of g is used. -/
theorem outgoing_energy_linear_bound {a b T M : ℝ} (hab : a < b) (hb : b < 0)
    (hT : 0 < T) (hM : 0 ≤ M) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Icc a b ×ˢ Icc 0 T))
    (hbound : ∀ p ∈ Icc a b ×ˢ Icc 0 T, |g p| ≤ M*p.2) :
    ∀ p ∈ Icc a b ×ˢ Icc 0 T,
      0 ≤ ((∫ t in 0..p.2, (g (p.1,t))^2)+
        (∫ s in p.1..b, ∫ t in 0..p.2, |s|⁻¹*(g (s,t))^2))/p.2^2 ∧
      ((∫ t in 0..p.2, (g (p.1,t))^2)+
        (∫ s in p.1..b, ∫ t in 0..p.2, |s|⁻¹*(g (s,t))^2))/p.2^2 ≤
          M^2*(1+(b-a)*|b|⁻¹)*p.2 := by
  intro p hp
  have hgc (s : ℝ) (hs : s ∈ Icc a b) : ContinuousOn (fun t => g (s,t)) (Icc 0 p.2) :=
    hg.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨hs,ht.1,ht.2.trans hp.2.2⟩)
  have hflux (s : ℝ) (hs : s ∈ Icc a b) :
      (∫ t in 0..p.2, (g (s,t))^2) ≤ M^2*p.2^3 := by
    have hh : (∫ t in 0..p.2, (g (s,t))^2) ≤ ∫ t in 0..p.2, (M*p.2)^2 := by
      apply intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hp.2.1
        (((hgc s hs).pow 2).intervalIntegrable_of_Icc hp.2.1) intervalIntegrable_const
      intro t ht
      have hbnd := (hbound (s,t) ⟨hs,ht.1,ht.2.trans hp.2.2⟩).trans
        (mul_le_mul_of_nonneg_left ht.2 hM)
      have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hM hp.2.1)).mpr hbnd
      change (g (s,t))^2 ≤ (M*p.2)^2
      simpa only [sq_abs] using hsq
    apply hh.trans_eq
    rw [intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul]
    ring
  have hiBound : ∀ s ∈ Icc p.1 b,
      (∫ t in 0..p.2, |s|⁻¹*(g (s,t))^2) ≤ |b|⁻¹*(M^2*p.2^3) := by
    intro s hs
    rw [intervalIntegral.integral_const_mul]
    have hs' : s ∈ Icc a b := ⟨hp.1.1.trans hs.1,hs.2⟩
    have hs0 : s < 0 := hs.2.trans_lt hb
    have hbs : |b| ≤ |s| := by rw [abs_of_neg hb,abs_of_neg hs0]; linarith [hs.2]
    have hinv : |s|⁻¹ ≤ |b|⁻¹ := inv_le_inv₀ (abs_pos.mpr hs0.ne) (abs_pos.mpr hb.ne) |>.mpr hbs
    exact (mul_le_mul_of_nonneg_left (hflux s hs') (inv_nonneg.mpr (abs_nonneg s))).trans
      (mul_le_mul_of_nonneg_right hinv (mul_nonneg (sq_nonneg M) (pow_nonneg hp.2.1 3)))
  have hbulk : (∫ s in p.1..b, ∫ t in 0..p.2, |s|⁻¹*(g (s,t))^2) ≤
      (b-a)*|b|⁻¹*(M^2*p.2^3) := by
    have hc : ContinuousOn (fun s => ∫ t in 0..p.2, |s|⁻¹*(g (s,t))^2) (Icc p.1 b) := by
      have hfluxc : ContinuousOn (fun s : ℝ => ∫ t in 0..p.2, (g (s,t))^2) (Icc p.1 b) := (vertical_flux_continuous hab hT hg).comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun s hs => show (s,p.2) ∈ Icc a b ×ˢ Icc 0 T from
          ⟨⟨hp.1.1.trans hs.1,hs.2⟩,hp.2⟩)
      have hinvc : ContinuousOn (fun s : ℝ => |s|⁻¹) (Icc p.1 b) :=
        continuousOn_id.abs.inv₀ (fun s hs => abs_ne_zero.mpr (ne_of_lt (hs.2.trans_lt hb)))
      have hmul := hinvc.mul hfluxc
      exact hmul.congr (fun s hs => by
        change (∫ t in 0..p.2, |s|⁻¹*(g (s,t))^2) = |s|⁻¹*(∫ t in 0..p.2, (g (s,t))^2)
        rw [intervalIntegral.integral_const_mul])
    have hh := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hp.1.2
      (hc.intervalIntegrable_of_Icc hp.1.2) intervalIntegrable_const hiBound
    simp only [intervalIntegral.integral_const,smul_eq_mul] at hh
    apply hh.trans
    have hn : 0 ≤ |b|⁻¹*(M^2*p.2^3) := mul_nonneg
      (inv_nonneg.mpr (abs_nonneg b)) (mul_nonneg (sq_nonneg M) (pow_nonneg hp.2.1 3))
    nlinarith [mul_le_mul_of_nonneg_right (show b-p.1 ≤ b-a by linarith [hp.1.1]) hn]
  have hnon : 0 ≤ (∫ t in 0..p.2, (g (p.1,t))^2)+
      (∫ s in p.1..b, ∫ t in 0..p.2, |s|⁻¹*(g (s,t))^2) := by
    apply add_nonneg (intervalIntegral.integral_nonneg_of_forall hp.2.1 (fun t => sq_nonneg _))
    apply intervalIntegral.integral_nonneg_of_forall hp.1.2
    intro s
    exact intervalIntegral.integral_nonneg_of_forall hp.2.1 (fun t => by positivity)
  refine ⟨div_nonneg hnon (sq_nonneg _),?_⟩
  by_cases hzero : p.2 = 0
  · simp [hzero]
  · apply (div_le_iff₀ (sq_pos_of_ne_zero hzero)).2
    have hsum := add_le_add (hflux p.1 hp.1) hbulk
    nlinarith


/-- Graph node P5IMP-DCONT, top q4 step of C1
: the actual outgoing energy divided by
V² is continuous from a qualitative |g|<=M V bound, including the top
normal derivative for which no further V derivative is available. -/
theorem outgoing_energy_quotient_continuous {a b T M : ℝ}
    (hab : a < b) (hb : b < 0) (hT : 0 < T) (hM : 0 ≤ M)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (Icc a b ×ˢ Icc 0 T))
    (hbound : ∀ p ∈ Icc a b ×ˢ Icc 0 T, |g p| ≤ M*p.2) :
    ContinuousOn (fun p : ℝ × ℝ =>
      ((∫ t in 0..p.2, (g (p.1,t))^2)+
        (∫ s in p.1..b, ∫ t in 0..p.2, |s|⁻¹*(g (s,t))^2))/p.2^2) (Icc a b ×ˢ Icc 0 T) := by
  apply continuousOn_of_bottom_linear_bound (M := M^2*(1+(b-a)*|b|⁻¹))
  · exact (outgoing_energy_continuous hab hb hT hg).mono inter_subset_left |>.div
      ((continuousOn_snd.pow 2).mono inter_subset_left) (fun p hp => pow_ne_zero 2 hp.2)
  · intro u hu
    simp
  · exact outgoing_energy_linear_bound hab hb hT hM hg hbound

end CriticalCollapse.ExtOwnerC
