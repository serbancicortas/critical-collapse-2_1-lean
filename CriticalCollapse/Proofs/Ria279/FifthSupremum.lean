module

public import CriticalCollapse.Proofs.Ria279.FifthEnergy

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt LocRi191 Ri211

/-- C2PHI-I L45–46,L188–198: the source improved energy weight
W(u,v)=r(u,v)^5 Z(u,v)^2, Z=|u|^(d-1/2)|v|^(-d-1/2). -/
noncomputable def improvedWeight (d : ℝ) (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (r p)^5*(|p.1|^(d-1/2)*|p.2|^(-d-1/2))^2

/-- C2PHI-I L188–198: the set whose supremum is the actual normalized
energy M on a fixed punctured closed centre triangle. -/
def improvedEnergyRatios (D : Set (ℝ × ℝ)) (f r : ℝ × ℝ → ℝ)
    (d u v : ℝ) : Set ℝ :=
  {x | ∃ q ∈ centreTriangle u v, q.1 < q.2 ∧ x = energy D f q/improvedWeight d r q}

/-- Graph node C2PHI-E, Lemma 2.3a (C2PHI-I L186–198): the source Z
weight is bounded below on the compact negative triangle. -/
theorem c2phiE_Z_lower {u v d : ℝ} (hv : v < 0) (hd : 1/2 ≤ d)
    {q : ℝ × ℝ} (hq : q ∈ centreTriangle u v) :
    0 < |q.1|^(d-1/2)*|q.2|^(-d-1/2) ∧
      |u|⁻¹ ≤ |q.1|^(d-1/2)*|q.2|^(-d-1/2) := by
  have hqv : q.2 < 0 := hq.2.2.trans_lt hv
  have hqu : q.1 < 0 := hq.2.1.trans_lt hqv
  have hu : u < 0 := hq.1.trans_lt hqu
  have hU : 0 < |q.1| := abs_pos.mpr hqu.ne
  have hV : 0 < |q.2| := abs_pos.mpr hqv.ne
  have hVU : |q.2| ≤ |q.1| := by rw [abs_of_neg hqu,abs_of_neg hqv]; linarith only [hq.2.1]
  have hVu : |q.2| ≤ |u| := by rw [abs_of_neg hqv,abs_of_neg hu]; linarith only [hq.1,hq.2.1]
  have hratio := Real.one_le_rpow ((one_le_div hV).2 hVU) (show 0 ≤ d-1/2 by linarith only [hd])
  have he : |q.1|^(d-1/2)*|q.2|^(-d-1/2) = (|q.1|/|q.2|)^(d-1/2)/|q.2| := by
    rw [Real.div_rpow hU.le hV.le,div_eq_mul_inv (|q.1|^(d-1/2)) (|q.2|^(d-1/2)),
      ← Real.rpow_neg hV.le,div_eq_mul_inv _ |q.2|,← Real.rpow_neg_one |q.2|,
      mul_assoc,← Real.rpow_add hV]
    congr 1
    ring
  refine ⟨mul_pos (Real.rpow_pos_of_pos hU _) (Real.rpow_pos_of_pos hV _),?_⟩
  rw [he]
  have hm := div_le_div_of_nonneg_right hratio hV.le
  have hinv : 1/|u| ≤ 1/|q.2| := one_div_le_one_div_of_le hV hVu
  simpa only [one_div] using hinv.trans hm

/-- Graph node C2PHI-E, Lemma 2.3a (C2PHI-I L186–198): the actual
normalized energy set is bounded above and nonnegative. Finiteness is
proved using the source C3 regularity and two-jet conclusions, rather
than introduced as a bootstrap or result hypothesis. -/
theorem c2phiE_ratios_finite {D : Set (ℝ × ℝ)} {u v d : ℝ}
    (huv : u < v) (hv : v < 0) (hd : 1/2 ≤ d)
    {f r : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ 3 f D) (hsub : centreTriangle u v ⊆ D)
    (hzero : ∀ t ∈ Icc u v,
      partialU D f (t,t) = 0 ∧ partialV D f (t,t) = 0 ∧
      partialV D (partialU D f) (t,t) = 0 ∧ partialV D (partialV D f) (t,t) = 0)
    (hrad : ∀ q ∈ centreTriangle u v, (q.2-q.1)/4 ≤ r q) :
    BddAbove (improvedEnergyRatios D f r d u v) ∧
      ∀ x ∈ improvedEnergyRatios D f r d u v, 0 ≤ x := by
  obtain ⟨B,hB,hbound⟩ := c2phiE_fifthEnergy_finite huv.le hD hf hsub hzero hrad
  have hu : u < 0 := huv.trans hv
  have hU : 0 < |u| := abs_pos.mpr hu.ne
  have hquot : ∀ q ∈ centreTriangle u v, q.1 < q.2 →
      0 ≤ energy D f q/improvedWeight d r q ∧
      energy D f q/improvedWeight d r q ≤ B*|u|^2 := by
    intro q hq hlt
    have hZ := c2phiE_Z_lower hv hd hq
    have hr : 0 < r q := by linarith only [hrad q hq,hlt]
    have hZpos := hZ.1
    have hw : 0 < improvedWeight d r q := by dsimp [improvedWeight]; positivity
    have hEn : 0 ≤ energy D f q := add_nonneg
      (intervalIntegral.integral_nonneg hq.2.1 (fun _ _ => sq_nonneg _))
      (intervalIntegral.integral_nonneg hq.2.1 (fun _ _ => sq_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hZ.2 hU.le
    rw [mul_inv_cancel₀ hU.ne'] at hmul
    have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1) hmul 2
    rw [one_pow,mul_pow] at hsq
    have hm := mul_le_mul_of_nonneg_left hsq (show 0 ≤ B*(r q)^5 by positivity)
    refine ⟨div_nonneg hEn hw.le,(div_le_iff₀ hw).2 ?_⟩
    have hh := hbound q hq
    dsimp only [improvedWeight]
    nlinarith only [hh,hm]
  exact ⟨⟨B*|u|^2,by rintro x ⟨q,hq,hlt,rfl⟩; exact (hquot q hq hlt).2⟩,
    by rintro x ⟨q,hq,hlt,rfl⟩; exact (hquot q hq hlt).1⟩

/-- Graph node C2PHI-E, E1 absorption (C2PHI-I L200–213): once the
integrated Step 2 majorant is proved, the genuine finite supremum yields
exactly 256*C0^2. This is an intermediate lemma: its hStep premise is the
remaining integral estimate, and is not assumed in a node-root theorem. -/
theorem c2phiE_absorb_of_step {D : Set (ℝ × ℝ)} {u v d C ε : ℝ}
    (huv : u < v) (hv : v < 0) (hd : 1/2 ≤ d)
    (hsmall : C*ε ≤ 1/64) {f r : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ 3 f D) (hsub : centreTriangle u v ⊆ D)
    (hzero : ∀ t ∈ Icc u v,
      partialU D f (t,t) = 0 ∧ partialV D f (t,t) = 0 ∧
      partialV D (partialU D f) (t,t) = 0 ∧ partialV D (partialV D f) (t,t) = 0)
    (hrad : ∀ q ∈ centreTriangle u v, (q.2-q.1)/4 ≤ r q) :
    let M := sSup (improvedEnergyRatios D f r d u v)
    (∀ q ∈ centreTriangle u v, q.1 < q.2 →
      energy D f q ≤ (128*C^2+32*C*ε*M)*improvedWeight d r q) →
    energy D f (u,v) ≤ 256*C^2*improvedWeight d r (u,v) := by
  intro M hStep
  let S := improvedEnergyRatios D f r d u v
  obtain ⟨hbd,hpos⟩ := c2phiE_ratios_finite huv hv hd hD hf hsub hzero hrad
  have hroot : (u,v) ∈ centreTriangle u v := ⟨le_rfl,huv.le,le_rfl⟩
  have hmem : energy D f (u,v)/improvedWeight d r (u,v) ∈ S := ⟨(u,v),hroot,huv,rfl⟩
  have hne : S.Nonempty := ⟨_,hmem⟩
  have hM : 0 ≤ M := (hpos _ hmem).trans (le_csSup hbd hmem)
  have hWM : ∀ q ∈ centreTriangle u v, q.1 < q.2 → 0 < improvedWeight d r q := by
    intro q hq hlt
    have hr : 0 < r q := by linarith only [hrad q hq,hlt]
    have hZ := (c2phiE_Z_lower hv hd hq).1
    dsimp [improvedWeight]
    positivity
  have hineq : M ≤ 128*C^2+32*C*ε*M := csSup_le hne (by
    rintro x ⟨q,hq,hlt,rfl⟩
    exact (div_le_iff₀ (hWM q hq hlt)).2 (hStep q hq hlt))
  have hmSmall := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 32*M by positivity)
  have hMb : M ≤ 256*C^2 := by nlinarith only [hineq,hmSmall]
  have he := (div_le_iff₀ (hWM (u,v) hroot huv)).1 (le_csSup hbd hmem)
  have hm := mul_le_mul_of_nonneg_right hMb (hWM (u,v) hroot huv).le
  exact he.trans hm
/-- Graph node C2PHI-E, E1 absorption (C2PHI-I L200–213): once the
integrated Step 2 majorant is proved, the genuine finite supremum yields
exactly 256*C0^2. This is an intermediate lemma: its hStep premise is the
remaining integral estimate, and is not assumed in a node-root theorem. -/
theorem c2phiE_absorb_half_of_step {D : Set (ℝ × ℝ)} {u v d C : ℝ}
    (huv : u < v) (hv : v < 0) (hd : 1/2 ≤ d) {f r : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ 3 f D) (hsub : centreTriangle u v ⊆ D)
    (hzero : ∀ t ∈ Icc u v,
      partialU D f (t,t) = 0 ∧ partialV D f (t,t) = 0 ∧
      partialV D (partialU D f) (t,t) = 0 ∧ partialV D (partialV D f) (t,t) = 0)
    (hrad : ∀ q ∈ centreTriangle u v, (q.2-q.1)/4 ≤ r q) :
    let M := sSup (improvedEnergyRatios D f r d u v)
    (∀ q ∈ centreTriangle u v, q.1 < q.2 →
      energy D f q ≤ (128*C^2+M/2)*improvedWeight d r q) →
    energy D f (u,v) ≤ 256*C^2*improvedWeight d r (u,v) := by
  intro M hStep
  let S := improvedEnergyRatios D f r d u v
  obtain ⟨hbd,hpos⟩ := c2phiE_ratios_finite huv hv hd hD hf hsub hzero hrad
  have hroot : (u,v) ∈ centreTriangle u v := ⟨le_rfl,huv.le,le_rfl⟩
  have hmem : energy D f (u,v)/improvedWeight d r (u,v) ∈ S := ⟨(u,v),hroot,huv,rfl⟩
  have hne : S.Nonempty := ⟨_,hmem⟩
  have hM : 0 ≤ M := (hpos _ hmem).trans (le_csSup hbd hmem)
  have hWM : ∀ q ∈ centreTriangle u v, q.1 < q.2 → 0 < improvedWeight d r q := by
    intro q hq hlt
    have hr : 0 < r q := by linarith only [hrad q hq,hlt]
    have hZ := (c2phiE_Z_lower hv hd hq).1
    dsimp [improvedWeight]
    positivity
  have hineq : M ≤ 128*C^2+M/2 := csSup_le hne (by
    rintro x ⟨q,hq,hlt,rfl⟩
    exact (div_le_iff₀ (hWM q hq hlt)).2 (hStep q hq hlt))
  have hMb : M ≤ 256*C^2 := by nlinarith only [hineq]
  have he := (div_le_iff₀ (hWM (u,v) hroot huv)).1 (le_csSup hbd hmem)
  have hm := mul_le_mul_of_nonneg_right hMb (hWM (u,v) hroot huv).le
  exact he.trans hm

/-- Graph node C2PHI-E, Lemma 2.3a (C2PHI-I L186–213): the genuine
finite supremum controls every subtriangle flux, including Gamma. -/
theorem c2phiE_supremum_control {D : Set (ℝ × ℝ)} {u v d : ℝ}
    (huv : u < v) (hv : v < 0) (hd : 1/2 ≤ d)
    {f r : ℝ × ℝ → ℝ} (hD : UniqueDiffOn ℝ D)
    (hf : ContDiffOn ℝ 3 f D) (hsub : centreTriangle u v ⊆ D)
    (hzero : ∀ t ∈ Icc u v,
      partialU D f (t,t) = 0 ∧ partialV D f (t,t) = 0 ∧
      partialV D (partialU D f) (t,t) = 0 ∧ partialV D (partialV D f) (t,t) = 0)
    (hrad : ∀ q ∈ centreTriangle u v, (q.2-q.1)/4 ≤ r q) :
    let M := sSup (improvedEnergyRatios D f r d u v)
    0 ≤ M ∧ ∀ q ∈ centreTriangle u v, energy D f q ≤ M*improvedWeight d r q := by
  intro M
  obtain ⟨hbd,hpos⟩ := c2phiE_ratios_finite huv hv hd hD hf hsub hzero hrad
  have hroot : (u,v) ∈ centreTriangle u v := ⟨le_rfl,huv.le,le_rfl⟩
  have hmem : energy D f (u,v)/improvedWeight d r (u,v) ∈ improvedEnergyRatios D f r d u v :=
    ⟨(u,v),hroot,huv,rfl⟩
  have hM : 0 ≤ M := (hpos _ hmem).trans (le_csSup hbd hmem)
  refine ⟨hM,?_⟩
  intro q hq
  by_cases he : q.1 = q.2
  · have hr : 0 ≤ r q := by linarith only [hrad q hq,hq.2.1]
    have hw : 0 ≤ improvedWeight d r q := by dsimp [improvedWeight]; positivity
    simpa only [energy,he,intervalIntegral.integral_same,zero_add] using mul_nonneg hM hw
  · have hlt : q.1 < q.2 := lt_of_le_of_ne hq.2.1 he
    have hr : 0 < r q := by linarith only [hrad q hq,hlt]
    have hZ := (c2phiE_Z_lower hv hd hq).1
    have hw : 0 < improvedWeight d r q := by dsimp [improvedWeight]; positivity
    exact (div_le_iff₀ hw).1 (le_csSup hbd (show energy D f q/improvedWeight d r q ∈
      improvedEnergyRatios D f r d u v from ⟨q,hq,hlt,rfl⟩))

end CriticalCollapse.Ria279
