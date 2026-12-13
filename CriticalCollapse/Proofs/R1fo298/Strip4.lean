module

public import CriticalCollapse.Proofs.Strip294.TriangleGeometry
public import CriticalCollapse.Proofs.R1fu287.Main
public import CriticalCollapse.Proofs.Abel2.Scale
public import CriticalCollapse.Proofs.C3Gauge.Normalized
public import CriticalCollapse.Proofs.LocPos.Positivity
public import CriticalCollapse.Proofs.Loc4Thm171.Main
public import CriticalCollapse.Proofs.Loc4UcFix189.StripIn
public import CriticalCollapse.Proofs.Smr207.Norms
public import CriticalCollapse.Proofs.Loc4Tame157.Norms
public import CriticalCollapse.Proofs.Loc4D3.WordCalculus
public import CriticalCollapse.Proofs.Ria279.OwnerGeometrySeven
public import CriticalCollapse.Proofs.Loc4b.AvgR

@[expose] public section
namespace CriticalCollapse.R1fo298

open Set DoubleNull CentreExt

/-!
# Scale-uniform `C⁴` bounds on the self-similar centre strip (`R1F-STRIP4`)

Formalizes §1 (`R1F-STRIP4`, L.52–57) and §2.3 (L.232–244):
rescales the Proposition 3.1 solution around `p = (u, v) ∈ regionI c Λ uIn` with `v/u ≥ 1 - δ_s`
by `λ := |u| ≤ U_F`, restricts to the rescaled centre triangle `Δ_J` (via `R1F-STRIP4#triangle-geometry`),
verifies membership in the uniqueness class `𝒰_J` (via `LOCEX-POS`, `R1F-SCALE`, `LOC4-GAUGE`),
applies `LOC4-MAIN` with `K₄ = 1536` (`LOC4-STRIPIN`), and unscales back to `(u, v)`.
-/

private lemma classUJ_congr_data {Λ : ℝ} {F₁ F₂ : ℝ → ℝ} {t₀ δ : ℝ}
    (hF : EqOn F₁ F₂ (Icc t₀ (t₀ + δ)))
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)}
    (hX : X ∈ Loc4.classUJ Λ F₁ t₀ δ) :
    X ∈ Loc4.classUJ Λ F₂ t₀ δ := by
  dsimp only [Loc4.classUJ, mem_ofPred_eq] at hX ⊢
  rcases hX with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  intro p hp
  have hpc := h8 p hp
  have hp2 : p.2 ∈ Icc t₀ (t₀ + δ) := by
    have h0 : p.1 = 0 := hp.2
    have hD := hp.1
    rw [Loc4.deltaJ, mem_ofPred_eq] at hD
    rw [h0, add_zero, sub_zero] at hD
    exact ⟨hD.2.2.1, hD.2.2.2⟩
  refine ⟨hpc.1, hpc.2.1, hpc.2.2.1, hpc.2.2.2.1, ?_, hpc.2.2.2.2.2⟩
  rw [hpc.2.2.2.2.1, hF hp2]

private lemma isCenterNormalized_of_hasCenterData {D : Set (ℝ × ℝ)} {φΓ : ℝ → ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hdata : HasCenterData D φΓ Ω2 r φ) :
    Model2.IsCenterNormalized D r := by
  refine ⟨?_, ?_⟩
  · ext p
    simp only [mem_ofPred_eq, mem_inter_iff]
    constructor
    · rintro ⟨hp, hr0⟩
      exact ⟨hp, (hdata.1 p hp).1 |> fun _ => (hdata.1 p hp).2.mp hr0⟩
    · rintro ⟨hp, hcl⟩
      exact ⟨hp, (hdata.1 p hp).2.mpr hcl⟩
  · intro u hu
    exact (hdata.2 (u, u) hu rfl).1

private lemma modelHasCenterData_of_hasCenterData {c : ℝ} {D : Set (ℝ × ℝ)}
    {Ω2 r φ : ℝ × ℝ → ℝ} (hDneg : ∀ p ∈ D, p.1 < 0)
    (hdata : HasCenterData D (phiCenterLog c) Ω2 r φ) :
    Model2.HasCenterData D Ω2 φ (Abel2.selfSimilarData c) := by
  intro u hu
  have hu0 : u ≠ 0 := (hDneg (u, u) hu).ne
  have hh := hdata.2 (u, u) hu rfl
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (Abel2.selfSimilarData c) u :=
    Abel2.contDiffAt_selfSimilarData c hu0
  have heq : phiCenterLog c = Abel2.selfSimilarData c := rfl
  refine ⟨hcd, ?_, ?_, ?_, hh.2.2.2.2.1, hh.2.2.2.2.2.1, hh.2.2.2.2.2.2⟩
  · simpa only [heq] using hh.2.1
  · rw [hh.2.2.1, heq]; ring
  · rw [hh.2.2.2.1, heq]; ring

private noncomputable def rhoTCoeff (a b : Fin 2) : ℝ :=
  if a = 0 ∧ b = 0 then -(1 / 2 : ℝ) else (1 / 2 : ℝ)

private lemma rhoTCoeff_abs (a b : Fin 2) : |rhoTCoeff a b| = (1 / 2 : ℝ) := by
  fin_cases a <;> fin_cases b <;> norm_num [rhoTCoeff]

private lemma coe_rhoTMapLinear : (rhoTMapLinear : ℝ × ℝ → ℝ × ℝ) = rhoTMap := by
  funext q
  ext <;> simp [rhoTMapLinear, rhoTMap] <;> ring

private lemma rhoTMapLinear_coordDir (a : Fin 2) :
    rhoTMapLinear (Inv.coordDir a) = ∑ b : Fin 2, rhoTCoeff a b • Inv.coordDir b := by
  fin_cases a <;>
    ext <;> simp [rhoTMapLinear, Inv.coordDir, rhoTCoeff, Fin.sum_univ_two]

/-- Unscaling from `(ρ, t)` coordinates on `deltaJ t₀ δ` back to `(ū, v̄)` coordinates on
`centreTriangle t₀ (t₀ + δ)`: `|∂^β_{ū, v̄} f| ≤ max |∂^γ_{ρ, t} (f ∘ rhoTInv)|`
( L.242). -/
private lemma fieldPartial_unscale_rhoT {t₀ δ : ℝ} (hδ : 0 < δ) {k i : ℕ} (hi : i ≤ k)
    {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ k (pullbackRhoT f) (Loc4.deltaJ t₀ δ))
    {p : ℝ × ℝ} (hp : p ∈ centreTriangle t₀ (t₀ + δ))
    {B : ℝ}
    (hbound : ∀ γ : Fin i → Fin 2,
      |Inv.fieldPartial i (Loc4.deltaJ t₀ δ) (pullbackRhoT f) (rhoTMap p) γ| ≤ B)
    (d : Fin i → Fin 2) :
    |Inv.fieldPartial i (centreTriangle t₀ (t₀ + δ)) f p d| ≤ B := by
  let Δ := centreTriangle t₀ (t₀ + δ)
  let E := Loc4.deltaJ t₀ δ
  have hE_ud : UniqueDiffOn ℝ E := Loc4.uniqueDiffOn_deltaJ t₀ hδ
  have hΔ_ud : UniqueDiffOn ℝ Δ := uniqueDiffOn_centreTriangle (by linarith)
  have hpre : (rhoTMapLinear : ℝ × ℝ → ℝ × ℝ) ⁻¹' E = Δ := by
    rw [coe_rhoTMapLinear]
    ext q
    change rhoTMap q ∈ Loc4.deltaJ t₀ δ ↔ q ∈ Δ
    rw [← C3Gauge.loc4Gauge_deltaJ t₀ δ]
    change rhoTInv (rhoTMap q) ∈ Δ ↔ q ∈ Δ
    rw [rhoTInv_rhoTMap]
  have hcomp : pullbackRhoT f ∘ (rhoTMapLinear : ℝ × ℝ → ℝ × ℝ) = f := by
    rw [coe_rhoTMapLinear]
    funext q
    change f (rhoTInv (rhoTMap q)) = f q
    rw [rhoTInv_rhoTMap]
  have hderiv := rhoTMapLinear.iteratedFDerivWithin_comp_right hf hE_ud
    (by rw [hpre]; exact hΔ_ud) (x := p) (by show p ∈ (rhoTMapLinear : ℝ × ℝ → ℝ × ℝ) ⁻¹' E; rw [hpre]; exact hp)
    (by exact_mod_cast hi)
  rw [hpre, hcomp, coe_rhoTMapLinear] at hderiv
  have hfp : Inv.fieldPartial i Δ f p d =
      iteratedFDerivWithin ℝ i (pullbackRhoT f) E (rhoTMap p)
        (fun j => ∑ b : Fin 2, rhoTCoeff (d j) b • Inv.coordDir b) := by
    unfold Inv.fieldPartial
    rw [hderiv, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    congr 1
    funext j
    exact rhoTMapLinear_coordDir (d j)
  let M := iteratedFDerivWithin ℝ i (pullbackRhoT f) E (rhoTMap p)
  have hsum : M (fun j => ∑ b : Fin 2, rhoTCoeff (d j) b • Inv.coordDir b) =
      ∑ γ : Fin i → Fin 2, (∏ j, rhoTCoeff (d j) (γ j)) *
        Inv.fieldPartial i E (pullbackRhoT f) (rhoTMap p) γ := by
    rw [M.map_sum (fun j b => rhoTCoeff (d j) b • Inv.coordDir b)]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    rw [M.map_smul_univ (fun j => rhoTCoeff (d j) (γ j)) (fun j => Inv.coordDir (γ j)),
      smul_eq_mul]
    rfl
  rw [hfp]
  change |M (fun j => ∑ b : Fin 2, rhoTCoeff (d j) b • Inv.coordDir b)| ≤ B
  rw [hsum]
  calc
    |∑ γ : Fin i → Fin 2, (∏ j, rhoTCoeff (d j) (γ j)) *
        Inv.fieldPartial i E (pullbackRhoT f) (rhoTMap p) γ|
        ≤ ∑ γ : Fin i → Fin 2, |(∏ j, rhoTCoeff (d j) (γ j)) *
            Inv.fieldPartial i E (pullbackRhoT f) (rhoTMap p) γ| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ γ : Fin i → Fin 2, (∏ j, |rhoTCoeff (d j) (γ j)|) *
            |Inv.fieldPartial i E (pullbackRhoT f) (rhoTMap p) γ| := by
          refine Finset.sum_congr rfl (fun γ _ => ?_)
          rw [abs_mul, Finset.abs_prod]
    _ ≤ ∑ γ : Fin i → Fin 2, (1 / 2 : ℝ) ^ i * B := by
          refine Finset.sum_le_sum (fun γ _ => ?_)
          have hprod : (∏ j : Fin i, |rhoTCoeff (d j) (γ j)|) = (1 / 2 : ℝ) ^ i := by
            simp [rhoTCoeff_abs]
          rw [hprod]
          exact mul_le_mul_of_nonneg_left (hbound γ) (by positivity)
    _ = B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul]
          push_cast
          rw [← mul_assoc, ← mul_pow]
          norm_num

/-- Graph node `R1F-STRIP4`: for `c² ∈ [3/4, 1)` and `Λ < 0`, with `δ_s = δ₄(1536)/2 ∈ (0, 1/2]` and
`C = C₄(1536) > 0` depending only on `(c, |Λ|)` (in fact universal constants), any
`C²` centre-data double-null solution `(Ω², r, φ)` on `regionI c Λ (-U₃)` satisfies on
every `regionI c Λ uIn` (`uIn ∈ [-U_F, 0)`) in the strip `v / u ≥ 1 - δ_s`:
* `|∂^β_{u,v} φ| ≤ C |u|^{-|β|}` for `1 ≤ |β| ≤ 4`;
* `|∂^β_{u,v} r| ≤ C |u|^{1 - |β|}` for `1 ≤ |β| ≤ 5`;
* `|∂^β_{u,v} log Ω²| ≤ C |u|^{-|β|}` for `1 ≤ |β| ≤ 4`. -/
theorem r1fStrip4 (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ) (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) :
    let U₃ := R1fu287.r1fU_U3 Λ hΛ c hc₁ hc₂
    let U_F := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
    let δ_s := Strip294.r1fDeltaS
    let C := Loc4Thm171.mainC4 1536
    0 < δ_s ∧ δ_s ≤ 1 / 2 ∧ 0 < C ∧
    ∀ Ω2 r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Λ (regionI c Λ (-U₃)) Ω2 r φ →
      HasCenterData (regionI c Λ (-U₃)) (phiCenterLog c) Ω2 r φ →
      ∀ uIn ∈ Set.Ico (-U_F) 0,
        let R := regionI c Λ uIn
        ∀ p ∈ R, 1 - δ_s ≤ p.2 / p.1 →
          (∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ d : Fin i → Fin 2,
            |Inv.fieldPartial i R φ p d| ≤ C * |p.1| ^ (-(i : ℤ))) ∧
          (∀ i : ℕ, 1 ≤ i → i ≤ 5 → ∀ d : Fin i → Fin 2,
            |Inv.fieldPartial i R r p d| ≤ C * |p.1| ^ (1 - (i : ℤ))) ∧
          (∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ d : Fin i → Fin 2,
            |Inv.fieldPartial i R (fun q => Real.log (Ω2 q)) p d| ≤ C * |p.1| ^ (-(i : ℤ))) := by
  intro U₃ U_F δ_s C
  have hΔ := Strip294.r1fDelta_bounds
  have hConst := Loc4Thm171.loc4Main_constants_positive 1536
  refine ⟨hΔ.2.2.1, hΔ.2.2.2, hConst.2.1, ?_⟩
  intro Ω2 r φ hs hdata uIn huIn R p hp hx
  have hd : 0 < c ^ 2 := by linarith only [hc₁]
  have hU3_spec := R1fu287.r1fU_U3_spec hΛ hc₁ hc₂
  have hU3_pos : 0 < U₃ := hU3_spec.1
  have hU3_neg : -U₃ < 0 := neg_lt_zero.mpr hU3_pos
  have hU3_cut : |-U₃| ≤ Riabc272.bootstrapThreshold Λ (c ^ 2) (R1fu287.r1fK c |Λ|) := by
    rw [abs_neg, abs_of_pos hU3_pos]
    exact hU3_spec.2.2.2.2.1
  have hGeo3 := Ria279.mainPropositionRegionI_geometry7 hΛ hc₁ hc₂ hU3_neg hU3_cut hs hdata
  have hall3 : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (regionI c Λ (-U₃)) Ω2 r φ := hGeo3.1
  have hs4_R3 := hall3 4 (by norm_num)
  have hR3_neg : ∀ q ∈ regionI c Λ (-U₃), q.1 < 0 := fun _ hq => hq.2.1
  have hNorm3 : Model2.IsCenterNormalized (regionI c Λ (-U₃)) r :=
    isCenterNormalized_of_hasCenterData hdata
  have hCD3 : Model2.HasCenterData (regionI c Λ (-U₃)) Ω2 φ (Abel2.selfSimilarData c) :=
    modelHasCenterData_of_hasCenterData hR3_neg hdata
  have hgeom := (Strip294.r1fStrip4_triangleGeometry Λ hΛ c hc₁ hc₂).2.2.2.2.2.2
    uIn huIn p hp hx
  let lam := |p.1|
  let pbar : ℝ × ℝ := (-1, -(p.2 / p.1))
  let δ₄ := Strip294.r1fDelta4
  let t₀ := Strip294.r1fStripT0
  let Δ := Strip294.r1fStripDeltaJ
  let E := Loc4.deltaJ t₀ δ₄
  have hlam_pos : 0 < lam := hgeom.1
  have hlam_le_UF : lam ≤ U_F := hgeom.2.1
  have hUF_props := R1fu287.r1fUFOf_props hU3_pos hU3_spec.2.1
  have hlam_le_U3 : lam ≤ U₃ := hlam_le_UF.trans hUF_props.2.1.le
  have hpbar_mem : pbar ∈ Δ := hgeom.2.2.2.2.2.2.2.2.1
  have hscale_sub : Δ ⊆ Abel2.scaleDom lam (regionI c Λ (-U₃)) := hgeom.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hscale_p : (lam * pbar.1, lam * pbar.2) = p := hgeom.2.2.2.2.1
  have hδ4_pos : 0 < δ₄ := hΔ.1
  have ht0_lt : t₀ < t₀ + δ₄ := by linarith
  have hUD_Δ : UniqueDiffOn ℝ Δ := uniqueDiffOn_centreTriangle ht0_lt
  have hUD_E : UniqueDiffOn ℝ E := Loc4.uniqueDiffOn_deltaJ t₀ hδ4_pos
  have hC_E : IsCompact E := Loc4b.isCompact_deltaJ t₀ δ₄
  let Ω_lam := Abel2.scaleΩ lam Ω2
  let r_lam := Abel2.scaleR lam r
  let φ_lam := Abel2.scaleΦ lam c φ
  let D_lam := Abel2.scaleDom lam (regionI c Λ (-U₃))
  have hsc4 := Abel2.r1fScale (k := 4) (Λ := Λ) c hs4_R3 hlam_pos
  have hs4_Dlam : IsDoubleNullSolution 4 (lam ^ 2 * Λ) D_lam Ω_lam r_lam φ_lam := hsc4.1
  have hNorm_Dlam : Model2.IsCenterNormalized D_lam r_lam := hsc4.2.1 hNorm3
  have hCD_Dlam : Model2.HasCenterData D_lam Ω_lam φ_lam (Abel2.selfSimilarData c) :=
    hsc4.2.2.1 hCD3
  have hs4_Δ : IsDoubleNullSolution 4 (lam ^ 2 * Λ) Δ Ω_lam r_lam φ_lam :=
    Model2.isDoubleNullSolution_mono hs4_Dlam hscale_sub hUD_Δ
  have hs2_Δ : IsDoubleNullSolution 2 (lam ^ 2 * Λ) Δ Ω_lam r_lam φ_lam :=
    ⟨le_rfl, hs4_Δ.2.1, hs4_Δ.2.2.1.of_le (by norm_num),
      hs4_Δ.2.2.2.1.of_le (by norm_num), hs4_Δ.2.2.2.2.1.of_le (by norm_num),
      hs4_Δ.2.2.2.2.2⟩
  have hr_lam_diff : ∀ q ∈ Δ, DifferentiableWithinAt ℝ r_lam D_lam q := fun q hq =>
    (hs4_Dlam.2.2.2.1.differentiableOn (by norm_num)) q (hscale_sub hq)
  have hzr_Δ : ∀ t ∈ Icc t₀ (t₀ + δ₄), r_lam (t, t) = 0 := by
    intro t ht
    have hpt : (t, t) ∈ D_lam := hscale_sub ⟨ht.1, le_rfl, ht.2⟩
    have hcl : (t, t) ∈ D_lam ∩ centerLine := ⟨hpt, rfl⟩
    rw [← hNorm_Dlam.1] at hcl
    exact hcl.2
  have hnr_Δ : ∀ t ∈ Icc t₀ (t₀ + δ₄), partialV Δ r_lam (t, t) = 1 / 2 := by
    intro t ht
    have hpΔ : (t, t) ∈ Δ := ⟨ht.1, le_rfl, ht.2⟩
    rw [Model2.partialV_subset hscale_sub hUD_Δ hpΔ (hr_lam_diff (t, t) hpΔ)]
    exact hNorm_Dlam.2 t (hscale_sub hpΔ)
  have hΩ1_Δ : ∀ t ∈ Icc t₀ (t₀ + δ₄), Ω_lam (t, t) = 1 := fun t ht =>
    (hCD_Dlam t (hscale_sub ⟨ht.1, le_rfl, ht.2⟩)).2.2.2.2.1
  have hΛ'_lt : lam ^ 2 * Λ < 0 := mul_neg_of_pos_of_neg (sq_pos_of_pos hlam_pos) hΛ
  have hpos_Δ := LocPos.locexPos (hs2_Δ.2.2.2.1.of_le (by norm_num)) hΛ'_lt.le
    hs2_Δ.2.2.1.continuousOn (fun q hq => (hs2_Δ.2.2.2.2.2.1 q hq).le)
    (fun q hq => (hs2_Δ.2.2.2.2.2.2 q hq).2.1) hzr_Δ hnr_Δ
  have hRC_Δ : DoubleNull.HasRegularCentreOn (lam ^ 2 * Λ) Δ centerLine Ω_lam r_lam := by
    refine ⟨?_, ?_, ?_⟩
    · intro q hq
      have he : q.1 = q.2 := hq.2
      have eqq : q = (q.1, q.1) := Prod.ext rfl he.symm
      rw [eqq]
      exact hzr_Δ q.1 ⟨hq.1.1, he ▸ hq.1.2.2⟩
    · intro q hq
      exact (hpos_Δ q hq.1).2.2.2.2 (lt_of_le_of_ne hq.1.2.1 hq.2)
    · intro q hq
      have he : q.1 = q.2 := hq.2
      have eqq : q = (q.1, q.1) := Prod.ext rfl he.symm
      have ht : q.1 ∈ Icc t₀ (t₀ + δ₄) := ⟨hq.1.1, he ▸ hq.1.2.2⟩
      have hz : r_lam q = 0 := by rw [eqq]; exact hzr_Δ q.1 ht
      have hv : partialV Δ r_lam q = 1 / 2 := by rw [eqq]; exact hnr_Δ q.1 ht
      have hΩq : Ω_lam q = 1 := by rw [eqq]; exact hΩ1_Δ q.1 ht
      have hdiag : {t : ℝ | (t, t) ∈ Δ} = Icc t₀ (t₀ + δ₄) := by
        dsimp only [Δ, Strip294.r1fStripDeltaJ, t₀, δ₄]
        ext t; simp [centreTriangle]
      have hsum := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal
        (show DifferentiableWithinAt ℝ r_lam Δ (q.1, q.1) from by
          rw [← eqq]; exact hs2_Δ.2.2.2.1.differentiableOn (by norm_num) q hq.1)
        (fun t ht' => hzr_Δ t ⟨ht'.1, ht'.2.2⟩)
        (by rw [hdiag]; exact uniqueDiffOn_Icc ht0_lt q.1 ht)
        (by rw [← eqq]; exact hUD_Δ q hq.1) (by rw [← eqq]; exact hq.1)
      have hu : partialU Δ r_lam q = -(1 / 2 : ℝ) := by rw [← eqq] at hsum; linarith
      norm_num [hawkingMass, hz, hu, hv, hΩq]
  have hUJ_raw := (C3Gauge.loc4Gauge_classUJ hΛ'_lt hδ4_pos hs2_Δ hRC_Δ hnr_Δ hΩ1_Δ).2
  have hF_eq : EqOn (fun t => φ_lam (t, t)) (Loc4Uc185.loc4StripDatum c) (Icc t₀ (t₀ + δ₄)) := by
    intro t ht
    exact (hCD_Dlam t (hscale_sub ⟨ht.1, le_rfl, ht.2⟩)).2.1
  have hUJ : (pullbackRhoT r_lam, (fun q => Real.log (pullbackRhoT Ω_lam q)), pullbackRhoT φ_lam) ∈
      Loc4.classUJ (lam ^ 2 * Λ) (Loc4Uc185.loc4StripDatum c) t₀ δ₄ :=
    classUJ_congr_data hF_eq hUJ_raw
  have hΛ'1 : |lam ^ 2 * Λ| ≤ 1 := by
    rw [abs_mul, abs_of_pos (sq_pos_of_pos hlam_pos)]
    have hsq : lam ^ 2 ≤ U₃ ^ 2 := pow_le_pow_left₀ hlam_pos.le hlam_le_U3 2
    have hm := mul_le_mul_of_nonneg_left hsq (abs_nonneg Λ)
    have hU := hU3_spec.2.2.1
    linarith only [hm, hU]
  have hJ_sub : Icc t₀ (t₀ + δ₄) ⊆ Icc (-(5 : ℝ) / 4) (-(1 : ℝ) / 4) :=
    Strip294.r1fStripJ_subset
  have hF5 : ContDiffOn ℝ 5 (Loc4Uc185.loc4StripDatum c) (Icc t₀ (t₀ + δ₄)) := by
    intro t ht
    have ht_lt : t < 0 := by
      have ht' := hJ_sub ht
      linarith [ht'.2]
    have hne : -t ≠ 0 := by linarith
    have hca : ContDiffAt ℝ 5 (fun x : ℝ => -c * Real.log (-x)) t := by
      fun_prop (disch := exact hne)
    exact hca.contDiffWithinAt
  have hStripIn := Loc4UcFix189.loc4StripIn c hc₂
  have hc_abs : |c| ≤ 1 := by nlinarith [abs_nonneg c, sq_abs c, hc₂]
  have hF4_norm : (Flat.flatIntervalCmNorm t₀ δ₄ 4 (Loc4Uc185.loc4StripDatum c)).toReal ≤ 1536 := by
    have hsub_norm := Smr207.subinterval_norm_le (t₀ := -(5 : ℝ) / 4) (δ := 1) (α := t₀) (s := δ₄)
      one_pos hδ4_pos (F := Loc4Uc185.loc4StripDatum c) (j := 4) hStripIn.1
      (by have := hJ_sub ⟨le_rfl, ht0_lt.le⟩; exact this.1)
      (by have := hJ_sub ⟨ht0_lt.le, le_rfl⟩; linarith [this.2])
    have h1536 : 1536 * |c| ≤ 1536 := by nlinarith
    exact hsub_norm.trans (hStripIn.2.2.2.1.trans h1536)
  have hMain := Loc4Thm171.loc4Main hΛ'_lt hΛ'1 (by norm_num : (1 : ℝ) ≤ 1536) hδ4_pos
    hF5 hF4_norm le_rfl _ hUJ
  have hCk_r : Inv.fieldCkNorm 5 E (pullbackRhoT r_lam) ≤ C := by
    have h1 := Inv.fieldCkNorm_nonneg 4 E (fun q => Real.log (pullbackRhoT Ω_lam q))
    have h2 := Inv.fieldCkNorm_nonneg 4 E (pullbackRhoT φ_lam)
    dsimp only [C]
    linarith only [hMain, h1, h2]
  have hCk_ω : Inv.fieldCkNorm 4 E (fun q => Real.log (pullbackRhoT Ω_lam q)) ≤ C := by
    have h1 := Inv.fieldCkNorm_nonneg 5 E (pullbackRhoT r_lam)
    have h2 := Inv.fieldCkNorm_nonneg 4 E (pullbackRhoT φ_lam)
    dsimp only [C]
    linarith only [hMain, h1, h2]
  have hCk_φ : Inv.fieldCkNorm 4 E (pullbackRhoT φ_lam) ≤ C := by
    have h1 := Inv.fieldCkNorm_nonneg 5 E (pullbackRhoT r_lam)
    have h2 := Inv.fieldCkNorm_nonneg 4 E (fun q => Real.log (pullbackRhoT Ω_lam q))
    dsimp only [C]
    linarith only [hMain, h1, h2]
  have hE_eq_rhoT : rhoTDomain Δ = E := C3Gauge.loc4Gauge_deltaJ t₀ δ₄
  have hlΩ_lam4 : ContDiffOn ℝ 4 (fun q => Real.log (Ω_lam q)) Δ :=
    hs4_Δ.2.2.1.log (fun q hq => (hs4_Δ.2.2.2.2.2.1 q hq).ne')
  have hcd_rE : ContDiffOn ℝ 5 (pullbackRhoT r_lam) E := by
    rw [← hE_eq_rhoT]; exact contDiffOn_pullbackRhoT hs4_Δ.2.2.2.1
  have hcd_ωE : ContDiffOn ℝ 4 (pullbackRhoT (fun q => Real.log (Ω_lam q))) E := by
    rw [← hE_eq_rhoT]; exact contDiffOn_pullbackRhoT hlΩ_lam4
  have hcd_φE : ContDiffOn ℝ 4 (pullbackRhoT φ_lam) E := by
    rw [← hE_eq_rhoT]; exact contDiffOn_pullbackRhoT hs4_Δ.2.2.2.2.1
  have hlog_pb : (fun q => Real.log (pullbackRhoT Ω_lam q)) =
      pullbackRhoT (fun q => Real.log (Ω_lam q)) := rfl
  rw [hlog_pb] at hCk_ω
  have hqbar_mem : rhoTMap pbar ∈ E := hgeom.2.2.2.2.2.2.2.2.2.1
  have hpt_r_E : ∀ i ≤ 5, ∀ γ : Fin i → Fin 2,
      |Inv.fieldPartial i E (pullbackRhoT r_lam) (rhoTMap pbar) γ| ≤ C := fun i hi γ =>
    (le_csSup (Loc4Tame157.bddAbove_fieldCkSet hC_E hUD_E hcd_rE)
      ⟨i, hi, γ, rhoTMap pbar, hqbar_mem, rfl⟩).trans hCk_r
  have hpt_ω_E : ∀ i ≤ 4, ∀ γ : Fin i → Fin 2,
      |Inv.fieldPartial i E (pullbackRhoT (fun q => Real.log (Ω_lam q))) (rhoTMap pbar) γ| ≤ C :=
    fun i hi γ =>
      (le_csSup (Loc4Tame157.bddAbove_fieldCkSet hC_E hUD_E hcd_ωE)
        ⟨i, hi, γ, rhoTMap pbar, hqbar_mem, rfl⟩).trans hCk_ω
  have hpt_φ_E : ∀ i ≤ 4, ∀ γ : Fin i → Fin 2,
      |Inv.fieldPartial i E (pullbackRhoT φ_lam) (rhoTMap pbar) γ| ≤ C := fun i hi γ =>
    (le_csSup (Loc4Tame157.bddAbove_fieldCkSet hC_E hUD_E hcd_φE)
      ⟨i, hi, γ, rhoTMap pbar, hqbar_mem, rfl⟩).trans hCk_φ
  have hC0 : 0 ≤ C := hConst.2.1.le
  have hmem := R1fu287.r1fU_mem_prop31Thresholds hΛ hc₁ hc₂ huIn
  have huIn_le : -U₃ ≤ uIn := hmem.1.1
  have hp_R3 : p ∈ regionI c Λ (-U₃) :=
    R1fu287.regionI_subset_of_le huIn_le hp
  have hR_sub_R3 : R ⊆ regionI c Λ (-U₃) :=
    R1fu287.regionI_subset_of_le huIn_le
  have hUD_R : UniqueDiffOn ℝ R :=
    R1fu287.regionI_uniqueDiffOn hΛ hc₁ hc₂ huIn.2 hmem.2.2.2.1
  have hUD_R3 : UniqueDiffOn ℝ (regionI c Λ (-U₃)) := hs4_R3.2.1
  have hUD_Dlam : UniqueDiffOn ℝ D_lam := hs4_Dlam.2.1
  have hpbar_Dlam : pbar ∈ D_lam := hscale_sub hpbar_mem
  have hlam_eq_abs : lam = |p.1| := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro i hi1 hi4 d
    have hΔ_bound := fieldPartial_unscale_rhoT hδ4_pos hi4 hcd_φE hpbar_mem (hpt_φ_E i hi4) d
    have hsub_Dlam : Inv.fieldPartial i D_lam φ_lam pbar d =
        Inv.fieldPartial i Δ φ_lam pbar d := by
      unfold Inv.fieldPartial
      exact (iteratedFDerivWithin_subset hscale_sub hUD_Δ hUD_Dlam
        (hs4_Dlam.2.2.2.2.1.of_le (by exact_mod_cast hi4)) hpbar_mem).symm ▸ rfl
    have hsc := (hsc4.2.2.2 i hi1 pbar hpbar_Dlam (fun j => Inv.coordDir (d j))).1 hi4
    have hsub_R : Inv.fieldPartial i R φ p d = Inv.fieldPartial i (regionI c Λ (-U₃)) φ p d := by
      unfold Inv.fieldPartial
      exact congrArg (fun M => M (fun j => Inv.coordDir (d j)))
        (iteratedFDerivWithin_subset hR_sub_R3 hUD_R hUD_R3
          (hs4_R3.2.2.2.2.1.of_le (by exact_mod_cast hi4)) hp)
    rw [hsub_R]
    nth_rw 1 [← hscale_p]
    change |iteratedFDerivWithin ℝ i φ (regionI c Λ (-U₃)) (lam * pbar.1, lam * pbar.2)
        (fun j => Inv.coordDir (d j))| ≤ C * |p.1| ^ (-(i : ℤ))
    rw [hsc, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hlam_pos i))]
    change (lam ^ i)⁻¹ * |Inv.fieldPartial i D_lam φ_lam pbar d| ≤ C * |p.1| ^ (-(i : ℤ))
    rw [hsub_Dlam, ← hlam_eq_abs, zpow_neg, zpow_natCast, mul_comm C]
    exact mul_le_mul_of_nonneg_left hΔ_bound (by positivity)
  · intro i hi1 hi5 d
    have hΔ_bound := fieldPartial_unscale_rhoT hδ4_pos hi5 hcd_rE hpbar_mem (hpt_r_E i hi5) d
    have hsub_Dlam : Inv.fieldPartial i D_lam r_lam pbar d =
        Inv.fieldPartial i Δ r_lam pbar d := by
      unfold Inv.fieldPartial
      exact (iteratedFDerivWithin_subset hscale_sub hUD_Δ hUD_Dlam
        (hs4_Dlam.2.2.2.1.of_le (by exact_mod_cast hi5)) hpbar_mem).symm ▸ rfl
    have hsc := (hsc4.2.2.2 i hi1 pbar hpbar_Dlam (fun j => Inv.coordDir (d j))).2 (by omega)
    have hsub_R : Inv.fieldPartial i R r p d = Inv.fieldPartial i (regionI c Λ (-U₃)) r p d := by
      unfold Inv.fieldPartial
      exact congrArg (fun M => M (fun j => Inv.coordDir (d j)))
        (iteratedFDerivWithin_subset hR_sub_R3 hUD_R hUD_R3
          (hs4_R3.2.2.2.1.of_le (by exact_mod_cast hi5)) hp)
    rw [hsub_R]
    nth_rw 1 [← hscale_p]
    change |iteratedFDerivWithin ℝ i r (regionI c Λ (-U₃)) (lam * pbar.1, lam * pbar.2)
        (fun j => Inv.coordDir (d j))| ≤ C * |p.1| ^ (1 - (i : ℤ))
    rw [hsc, abs_mul, abs_of_pos (mul_pos hlam_pos (inv_pos.mpr (pow_pos hlam_pos i)))]
    change lam * (lam ^ i)⁻¹ * |Inv.fieldPartial i D_lam r_lam pbar d| ≤ C * |p.1| ^ (1 - (i : ℤ))
    have hz : lam * (lam ^ i)⁻¹ = |p.1| ^ (1 - (i : ℤ)) := by
      rw [← hlam_eq_abs, sub_eq_add_neg, zpow_add₀ hlam_pos.ne', zpow_one, zpow_neg, zpow_natCast]
    rw [hsub_Dlam, hz, mul_comm C]
    exact mul_le_mul_of_nonneg_left hΔ_bound (by positivity)
  · intro i hi1 hi4 d
    have hΔ_bound := fieldPartial_unscale_rhoT hδ4_pos hi4 hcd_ωE hpbar_mem (hpt_ω_E i hi4) d
    have hlΩ_R3 : ContDiffOn ℝ 4 (fun q => Real.log (Ω2 q)) (regionI c Λ (-U₃)) :=
      hs4_R3.2.2.1.log (fun q hq => (hs4_R3.2.2.2.2.2.1 q hq).ne')
    have hsc_raw := Abel2.iteratedFDerivWithin_scale hlΩ_R3 hUD_R3 hUD_Dlam hpbar_Dlam
      (by exact_mod_cast hi4) (fun j => Inv.coordDir (d j))
    have heq_lΩ : (fun q => Real.log (Ω2 (lam * q.1, lam * q.2))) =
        (fun q => Real.log (Ω_lam q)) := rfl
    rw [heq_lΩ] at hsc_raw
    have hlΩ_Dlam4 : ContDiffOn ℝ 4 (fun q => Real.log (Ω_lam q)) D_lam :=
      hs4_Dlam.2.2.1.log (fun q hq => (hs4_Dlam.2.2.2.2.2.1 q hq).ne')
    have hsub_Dlam : Inv.fieldPartial i D_lam (fun q => Real.log (Ω_lam q)) pbar d =
        Inv.fieldPartial i Δ (fun q => Real.log (Ω_lam q)) pbar d := by
      unfold Inv.fieldPartial
      exact (iteratedFDerivWithin_subset hscale_sub hUD_Δ hUD_Dlam
        (hlΩ_Dlam4.of_le (show (i : WithTop ℕ∞) ≤ 4 from by exact_mod_cast hi4)) hpbar_mem).symm ▸ rfl
    have hsub_R : Inv.fieldPartial i R (fun q => Real.log (Ω2 q)) p d =
        Inv.fieldPartial i (regionI c Λ (-U₃)) (fun q => Real.log (Ω2 q)) p d := by
      unfold Inv.fieldPartial
      exact congrArg (fun M => M (fun j => Inv.coordDir (d j)))
        (iteratedFDerivWithin_subset hR_sub_R3 hUD_R hUD_R3
          (hlΩ_R3.of_le (show (i : WithTop ℕ∞) ≤ 4 from by exact_mod_cast hi4)) hp)
    rw [hsub_R]
    nth_rw 1 [← hscale_p]
    change |iteratedFDerivWithin ℝ i (fun q => Real.log (Ω2 q)) (regionI c Λ (-U₃))
        (lam * pbar.1, lam * pbar.2) (fun j => Inv.coordDir (d j))| ≤ C * |p.1| ^ (-(i : ℤ))
    have hinv : iteratedFDerivWithin ℝ i (fun q => Real.log (Ω2 q)) (regionI c Λ (-U₃))
          (lam * pbar.1, lam * pbar.2) (fun j => Inv.coordDir (d j)) =
        (lam ^ i)⁻¹ * Inv.fieldPartial i D_lam (fun q => Real.log (Ω_lam q)) pbar d := by
      change _ = (lam ^ i)⁻¹ * iteratedFDerivWithin ℝ i (fun q => Real.log (Ω_lam q)) D_lam pbar
          (fun j => Inv.coordDir (d j))
      rw [hsc_raw]
      field_simp [hlam_pos.ne']
    rw [hinv, abs_mul, abs_of_pos (inv_pos.mpr (pow_pos hlam_pos i)), hsub_Dlam, ← hlam_eq_abs,
      zpow_neg, zpow_natCast, mul_comm C]
    exact mul_le_mul_of_nonneg_left hΔ_bound (by positivity)

/-- Corollary of `r1fStrip4` for any `C²` centre-data solution defined directly on
`R = regionI c Λ uIn` (`uIn ∈ [-U_F, 0)`), obtained via `R1F-U` restriction/uniqueness. -/
theorem r1fStrip4_on_regionI (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ) (hc₁ : 3 / 4 ≤ c ^ 2) (hc₂ : c ^ 2 < 1) :
    let U_F := R1fu287.r1fU_UF Λ hΛ c hc₁ hc₂
    let δ_s := Strip294.r1fDeltaS
    let C := Loc4Thm171.mainC4 1536
    0 < δ_s ∧ δ_s ≤ 1 / 2 ∧ 0 < C ∧
    ∀ uIn ∈ Set.Ico (-U_F) 0,
      let R := regionI c Λ uIn
      ∀ Ω2 r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ R Ω2 r φ →
        HasCenterData R (phiCenterLog c) Ω2 r φ →
        ∀ p ∈ R, 1 - δ_s ≤ p.2 / p.1 →
          (∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ d : Fin i → Fin 2,
            |Inv.fieldPartial i R φ p d| ≤ C * |p.1| ^ (-(i : ℤ))) ∧
          (∀ i : ℕ, 1 ≤ i → i ≤ 5 → ∀ d : Fin i → Fin 2,
            |Inv.fieldPartial i R r p d| ≤ C * |p.1| ^ (1 - (i : ℤ))) ∧
          (∀ i : ℕ, 1 ≤ i → i ≤ 4 → ∀ d : Fin i → Fin 2,
            |Inv.fieldPartial i R (fun q => Real.log (Ω2 q)) p d| ≤ C * |p.1| ^ (-(i : ℤ))) := by
  intro U_F δ_s C
  have hbase := r1fStrip4 Λ hΛ c hc₁ hc₂
  obtain ⟨hδ1, hδ2, hC, hmain⟩ := hbase
  refine ⟨hδ1, hδ2, hC, ?_⟩
  obtain ⟨_, _, _, _, _, _, _, Ω0, r0, φ0, hs0, hdata0, _, _, hrest⟩ :=
    R1fu287.r1fU Λ hΛ c hc₁ hc₂
  intro uIn huIn R Ω2 r φ hs hdata p hp hx
  obtain ⟨_, _, _, _, huniq⟩ := hrest uIn huIn
  obtain ⟨hΩeq, hreq, hφeq⟩ := huniq Ω2 r φ hs hdata
  have h0 := hmain Ω0 r0 φ0 (hs0 2 le_rfl) hdata0 uIn huIn p hp hx
  have hlΩeq : EqOn (fun q => Real.log (Ω2 q)) (fun q => Real.log (Ω0 q)) R := fun q hq =>
    congrArg Real.log (hΩeq hq)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi1 hi4 d
    rw [Loc4D3.fieldPartial_congr_on hφeq i hp d]
    exact h0.1 i hi1 hi4 d
  · intro i hi1 hi5 d
    rw [Loc4D3.fieldPartial_congr_on hreq i hp d]
    exact h0.2.1 i hi1 hi5 d
  · intro i hi1 hi4 d
    rw [Loc4D3.fieldPartial_congr_on hlΩeq i hp d]
    exact h0.2.2 i hi1 hi4 d

end CriticalCollapse.R1fo298
