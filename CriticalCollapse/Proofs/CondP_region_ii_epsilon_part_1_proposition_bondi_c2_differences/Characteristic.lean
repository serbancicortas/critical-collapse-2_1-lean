module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripPhysicalDomain
public import CriticalCollapse.Proofs.BdBondi.Identities
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section

namespace CriticalCollapse.Cond

open Set NCData Elem RrChainC

set_option autoImplicit false

/-- The incoming segment through a strip point reaches the matching
curve while staying in the strip, including on both end faces. -/
theorem firstStrip_bondi_matching_segment {c Λ uIn ε : ℝ}
    (hΛ : Λ < 0) (he : 0 < ε) (hc : cEps c ε ≠ 0) (hu : uIn < uEps ε)
    {p : ℝ × ℝ} (hp : p ∈ firstStrip c Λ uIn ε) :
    let b := uCurve (cEps c ε) Λ p.2
    b ∈ Icc p.1 (uEps ε) ∧ vCurve (cEps c ε) Λ b = p.2 ∧
      ∀ t ∈ Icc p.1 b, (t,p.2) ∈ firstStrip c Λ uIn ε := by
  intro b
  have hEnd := uEps_neg he
  have hpv : p.2 < 0 := hp.2.trans_lt (vCurveEps_neg _ _ _ _ hΛ hc hEnd)
  have hpu := hp.1.2.1.trans_lt hEnd
  have hcv : vCurve (cEps c ε) Λ b = p.2 :=
    Riid288.vCurve_uCurve (sq_pos_of_ne_zero hc) hΛ hpv
  have hbt : b ≤ uEps ε := by
    have hb0 := Riixi300.xi_uCurve_neg_of_neg hc hΛ hpv
    have hmono := O2Chain.o2Mj_curveMonotone (sq_pos_of_ne_zero hc) hΛ
    have h := hmono.le_iff_le (show b ∈ Iic 0 from hb0.le) (show uEps ε ∈ Iic 0 from hEnd.le)
    apply h.mp
    rw [hcv, ← Eps290.vCurveEps_eq_vCurve]
    exact hp.2
  have hqb : p.1 ≤ b :=
    (Riixi300.vCurve_le_iff_le_uCurve hc hΛ hpu hpv).1 (by
      simpa only [← Eps290.vCurveEps_eq_vCurve] using hp.1.2.2.1)
  refine ⟨⟨hqb,hbt⟩,hcv,?_⟩
  intro t ht
  have hReg : (t,p.2) ∈ O2Chain.characteristicRegion (cEps c ε) Λ p.1 p.2 := by
    refine ⟨ht.1,ht.2,?_,le_rfl⟩
    exact (Riixi300.vCurve_le_iff_le_uCurve hc hΛ
      (ht.2.trans_lt (hbt.trans_lt hEnd)) hpv).2 ht.2
  exact (MiscBGB.firstStrip_physical_integral_domain hΛ he hc hu).2.2 p hp hReg

/-- The physical incoming radius derivative decreases along each
outgoing section of the strip, by the mixed-radius equation. -/
theorem firstStrip_bondi_incoming_radius_le_trace {c Λ uIn ε : ℝ}
    (hΛ : Λ < 0) (he : 0 < ε) (hc : cEps c ε ≠ 0) (hu : uIn < uEps ε)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hD : firstStrip c Λ uIn ε ⊆ D)
    (hr : ∀ p ∈ firstStrip c Λ uIn ε, 0 < r p)
    {p : ℝ × ℝ} (hp : p ∈ firstStrip c Λ uIn ε) :
    partialU D r p ≤ partialU D r (p.1, vCurveEps c Λ ε p.1) := by
  let a := vCurveEps c Λ ε p.1
  let g := fun v : ℝ => (p.1,v)
  let f := partialU D r ∘ g
  have hm : MapsTo g (Icc a p.2) (firstStrip c Λ uIn ε) := by
    intro v hv
    exact ⟨⟨hp.1.1,hp.1.2.1,hv.1,hv.2.trans hp.1.2.2.2⟩,hv.2.trans hp.2⟩
  have hg (v : ℝ) : HasDerivAt g (0,1) v := by
    simpa [g] using (hasDerivAt_const v p.1).prodMk (hasDerivAt_id v)
  have hreg : ContDiffOn ℝ 1 (partialU D r) D :=
    Calc.contDiffOn_partialU hsol.2.1 (hsol.2.2.2.1.of_le (by norm_num))
  have hder (v : ℝ) (hv : v ∈ Icc a p.2) :
      HasDerivWithinAt f (partialV D (partialU D r) (g v)) (Icc a p.2) v := by
    have hd := (hreg.differentiableOn (by norm_num) _ (hD (hm hv))).hasFDerivWithinAt
    exact hd.comp_hasDerivWithinAt v (hg v).hasDerivWithinAt (hm.mono_right hD)
  have hanti : AntitoneOn f (Icc a p.2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact hreg.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
        (hm.mono_right hD)
    · intro v hv
      have hv' : v ∈ Icc a p.2 := interior_subset hv
      exact ((hder v hv').hasDerivAt (mem_interior_iff_mem_nhds.mp hv)).differentiableAt.differentiableWithinAt
    · intro v hv
      have hv' : v ∈ Icc a p.2 := interior_subset hv
      have hmem := hD (hm hv')
      have hclosed : g v ∈ closure (interior D) :=
        closure_mono (interior_mono hD)
          ((MiscBGB.firstStrip_physical_integral_domain hΛ he hc hu).2.1 (hm hv'))
      rw [((hder v hv').hasDerivAt (mem_interior_iff_mem_nhds.mp hv)).deriv,
        ← DoubleNull.partialU_partialV_comm (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1 hmem hclosed]
      have heq := (hsol.2.2.2.2.2.2 _ hmem).2.1
      have hnonpos : Λ * Ω (g v) * r (g v) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hΛ.le (hsol.2.2.2.2.2.1 _ hmem).le)
          (hr _ (hm hv')).le
      linarith only [heq, hnonpos]
  exact hanti ⟨le_rfl,hp.1.2.2.1⟩ ⟨hp.1.2.2.1,le_rfl⟩ hp.1.2.2.1

/-- A uniform incoming-radius comparison and the background trace
give the nonpositive perturbed incoming derivative used in transport. -/
theorem firstStrip_bondi_incoming_radius_nonpos {c Λ uIn ε A C : ℝ}
    (hΛ : Λ < 0) (he : 0 < ε) (hc : cEps c ε ≠ 0) (hu : uIn < uEps ε)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hsmall : |uIn| ≤ min 1 (1 / (4 * (C + 1))))
    (hεsmall : ε ≤ 1 / (4 * (A + 1)))
    {D DB : Set (ℝ × ℝ)} {Ω re φ r : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 Λ D Ω re φ)
    (hD : firstStrip c Λ uIn ε ⊆ D)
    (hr : ∀ p ∈ firstStrip c Λ uIn ε, 0 < re p)
    (htrace : ∀ u ∈ Icc uIn (uEps ε),
      |partialU DB r (u,vCurveEps c Λ ε u) + 1/2| ≤ C * |u|^2)
    (hcompare : ∀ u ∈ Icc uIn (uEps ε),
      |partialU D re (u,vCurveEps c Λ ε u) -
        partialU DB r (u,vCurveEps c Λ ε u)| ≤ A * ε) :
    ∀ p ∈ firstStrip c Λ uIn ε, partialU D re p ≤ 0 := by
  intro p hp
  have hmem : p.1 ∈ Icc uIn (uEps ε) := ⟨hp.1.1,hp.1.2.1⟩
  have hx : |p.1| ≤ |uIn| := by
    rw [abs_of_neg (hmem.2.trans_lt (uEps_neg he)), abs_of_neg (hu.trans (uEps_neg he))]
    exact neg_le_neg hmem.1
  have hx1 := hx.trans (hsmall.trans (min_le_left _ _))
  have hCx : C * |p.1|^2 ≤ 1/4 := by
    calc
      _ ≤ (C+1)*|p.1| :=
        mul_le_mul (by linarith) (by nlinarith [abs_nonneg p.1]) (sq_nonneg _) (by linarith)
      _ ≤ (C+1)*(1/(4*(C+1))) :=
        mul_le_mul_of_nonneg_left (hx.trans (hsmall.trans (min_le_right _ _))) (by linarith)
      _ = _ := by field_simp
  have hAe : A * ε ≤ 1/4 := by
    calc
      _ ≤ (A+1)*ε := mul_le_mul_of_nonneg_right (by linarith) he.le
      _ ≤ (A+1)*(1/(4*(A+1))) := mul_le_mul_of_nonneg_left hεsmall (by linarith)
      _ = _ := by field_simp
  have hb := le_trans (le_abs_self _) ((htrace p.1 hmem).trans hCx)
  have hd := le_trans (le_abs_self _) ((hcompare p.1 hmem).trans hAe)
  have hm := firstStrip_bondi_incoming_radius_le_trace hΛ he hc hu hsol hD hr hp
  linarith only [hm,hb,hd]

end CriticalCollapse.Cond
