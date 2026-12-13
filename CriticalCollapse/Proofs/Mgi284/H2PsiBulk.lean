module

public import CriticalCollapse.Proofs.Mgi284.H2InheritedBulk
public import CriticalCollapse.Proofs.Mgi284.H2EnergyCarrier

@[expose] public section
namespace CriticalCollapse.Mgi284
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290

/-- Graph node `MG-H2#coeff-kappa`, MASS-GAP L513–514: the continuous
jet J=3X/2+r X_r has weighted bulk at most (A+Ã)^2 on every truncation.
The premises are precisely the inherited weighted MG-H1-IMP energy clauses. -/
theorem mgH2_psi_bulk_of_inputs {k : ℕ} {Λ R A At : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) (hA : 0 < A) (hAt : 0 < At)
    (hibulk : IntegrableOn (fun q : ℝ × ℝ => q.2 ^ (-(1 / 100 : ℝ)) *
      (partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 / q.2 +
        bondiPsi D r φ a q ^ 2 / q.2 ^ 3)) (bondiDomain D r u₀ a) volume)
    (hebulk : sSup ((fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-(1 / 100 : ℝ)) *
      partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r t,y) ^ 2) '' Ico u₀ a) +
      (∫ q in bondiDomain D r u₀ a, q.2 ^ (-(1 / 100 : ℝ)) *
        (partialV (bondiImage D r a) (bondiPsi D r φ a) q ^ 2 / q.2 +
          bondiPsi D r φ a q ^ 2 / q.2 ^ 3)) ≤ (A ^ 2 + At ^ 2) / 50)
    {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₀,a)))
    {u₁ : ℝ} (h01 : u₀ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv hu r₁ ⟨hr₁.1.le,hr₁.2⟩) :
    let U := bondiImage D r a
    let X := bondiX D r φ a
    (∫ s in (uB D r u₀)..(uB D r u₁),
      ∫ y in (0 : ℝ)..generatorRadius hd hDp hv hu s r₁,
        y ^ (-(1 / 100 : ℝ)) * ((3 / 2 : ℝ) * X (s,y) + y * partialV U X (s,y)) ^ 2) ≤
          (A + At) ^ 2 := by
  dsimp only
  let ρ : ℝ := 1 / 100
  let U := bondiImage D r a
  let X := bondiX D r φ a
  let ps := bondiPsi D r φ a
  let J := fun q : ℝ × ℝ => (3 / 2 : ℝ) * X q + q.2 * partialV U X q
  let G := fun q => J q ^ 2 + X q ^ 2
  let F := fun q : ℝ × ℝ => q.2 ^ (-ρ) * (partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3)
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hXc := (Mgh2292.fullBondi_w_X_C1 hΛ hd ha hDp hv).2.continuousOn
  have hXrc := bondiX_partialV_continuousOn (φ := φ) hΛ hd ha hDp hv
  have hJc : ContinuousOn J U := (continuousOn_const.mul hXc).add (continuousOn_snd.mul hXrc)
  have hGc : ContinuousOn G U := (hJc.pow 2).add (hXc.pow 2)
  have hUnn : ∀ q ∈ U, 0 ≤ q.2 := by
    rintro _ ⟨p,hp,rfl⟩; exact (hd.2.2.2.2.2.2.1 p (hDp hp)).1
  have hFG : ∀ q ∈ U, F q = q.2 ^ (-ρ) * G q := by
    intro q hq
    rcases eq_or_lt_of_le (hUnn q hq) with hz | hpos
    · dsimp only [F]; rw [← hz,Real.zero_rpow (by norm_num [ρ] : -ρ ≠ 0)]; simp only [zero_mul]
    · dsimp only [F,G,J]
      rw [psi_deriv_sq_div hΛ hd hDp hv hq hpos,
        bondiPsi_sq (D := D) (r := r) (φ := φ) (a := a) hpos.le]
      field_simp; rfl
  have hFn : ∀ q ∈ bondiDomain D r u₀ a, 0 ≤ F q := by
    rintro _ ⟨p,hp,rfl⟩
    have hr := (hd.2.2.2.2.2.2.1 p (hDp (mem_deltaP_iff.mpr
      ⟨hu.1.trans hp.1,hp.2.1,hp.2.2.1,hp.2.2.2⟩))).1
    dsimp only [F]; positivity
  have hmono := mgH1Imp_weighted_double_mono hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v
    (ρ := ρ) (F := fun q => q.2 ^ (-ρ) * J q ^ 2) (G := F)
    (by norm_num [ρ]) (hJc.pow 2) (fun _ _ _ => rfl) hGc (fun q hq _ => hFG q hq)
    (fun t ht y hy => by
      obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv hu ⟨ht.1,ht.2.trans_lt h1a⟩
        ⟨hy.1.le,hy.2.le.trans ((generatorRadius_slice_facts hΛ hρ₀ hm hd hDp hv ha2 hu hr₁ h01 h1a h1v).1 t ht).2.2.2⟩
      rw [hFG _ ⟨(t,v),hp,he⟩]
      exact mul_le_mul_of_nonneg_left (by dsimp only [G]; nlinarith only [sq_nonneg (X (uB D r t,y))])
        (Real.rpow_nonneg hy.1.le (-ρ)))
  have hrestrict := mgH2_weighted_bulk_restrict hΛ hd hρ₀ hm hDp hv ha2 hu hr₁ h01 h1a h1v
    (by norm_num [ρ] : ρ < 1) hGc hFG hibulk hFn
  have hsupnn : 0 ≤ sSup ((fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-ρ) * partialV U ps (uB D r t,y) ^ 2) '' Ico u₀ a) := by
    apply Real.sSup_nonneg
    rintro _ ⟨t,ht,rfl⟩
    have hr := (hd.2.2.2.2.2.2.1 (t,a) (hDp (mem_deltaP_iff.mpr
      ⟨hu.1.trans ht.1,ht.2.le,le_rfl,ht.2⟩))).1
    exact intervalIntegral.integral_nonneg hr (fun y hy => mul_nonneg (Real.rpow_nonneg hy.1 _) (sq_nonneg _))
  have hb : (∫ q in bondiDomain D r u₀ a, F q) ≤ (A + At) ^ 2 := by
    change _ + (∫ q in bondiDomain D r u₀ a, F q) ≤ _ at hebulk
    nlinarith only [hebulk,hsupnn,sq_nonneg A,sq_nonneg At,mul_pos hA hAt]
  exact hmono.trans (hrestrict.trans hb)

end CriticalCollapse.Mgi284
