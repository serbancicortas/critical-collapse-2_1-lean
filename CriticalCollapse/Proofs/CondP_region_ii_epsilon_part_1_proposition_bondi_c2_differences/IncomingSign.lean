module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_bondi_c2_differences.Characteristic
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition_bondi_c2_differences.FirstOrder
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.FrontierGT.BackgroundCurve

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem NCData RrChainC

set_option autoImplicit false

/-- The incoming radius derivative in the target perturbation has the
sign required by the transport estimate. The cutoffs are uniform in
both fields and the cone. -/
theorem firstStrip_bondi_incoming_sign_of_comparisons {n : ℕ} (hn : 4 ≤ n)
    {Λ η B : ℝ} (hΛ : Λ < 0) (hη : 0 < η) (hη₁ : η ≤ 1) (hB : 0 < B) :
    let c := b0c n
    let θ := η / (40 * (n : ℝ))
    ∃ U > 0, ∃ E > 0, E ≤ 1 / 16 ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog c)
        (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Ioo 0 (min E (eps1 uIn)),
      let S := firstStrip c Λ uIn ε
      let T := EpsChainB.firstStripV n c Λ uIn ε
      let inv := fun z : ℝ × ℝ => (z.1,b0vOfV n z.2)
      ∀ (D : Set (ℝ × ℝ)) (Ωε rε φε : ℝ × ℝ → ℝ),
        S ⊆ D → S ⊆ b0D uIn → IsDoubleNullSolution 3 Λ D Ωε rε φε →
        (∀ p ∈ S, |p.1| / B ≤ rε p) →
        (∀ z ∈ T, |NCData.differenceU T (rε ∘ inv) rb z| ≤
          B * θ⁻¹ * ε * |z.1|^(2 - θ)) →
        ∀ p ∈ S, partialU D rε p ≤ 0 := by
  intro c θ
  obtain ⟨e, he, U₀, hU₀, C, hC, hBG, H⟩ := FrontierGT.bgCeps hn hΛ
  let A := B * θ⁻¹
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ : 0 < θ := by dsimp [θ]; positivity
  have hθsmall : θ ≤ 2 := by
    dsimp only [θ]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hA : 0 < A := by dsimp [A]; positivity
  let U := min U₀ (min (1/2) (1/(4*(C+1))))
  let E := min (1/16) (min (min e (1/20)) (1/(4*(A+1))))
  have hU : 0 < U := lt_min hU₀ (lt_min (by norm_num) (by positivity))
  have hE : 0 < E := lt_min (by norm_num) (lt_min hBG (by positivity))
  refine ⟨U,hU,E,hE,min_le_left _ _,?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hs hcenter ε hε S T inv D Ωε rε φε hD hDB hsol hsize hdiff
  have hUhalf : U ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hUsmall : U ≤ 1/(4*(C+1)) := (min_le_right _ _).trans (min_le_right _ _)
  have huAbs : |uIn| ≤ U := by rw [abs_of_neg hu.2]; exact neg_le.mp hu.1
  have hu1 : -1 < uIn := by linarith only [hu.1,hUhalf]
  have heCut := hε.2.le.trans (min_le_left _ _)
  have he16 := heCut.trans (min_le_left _ _)
  have heSmall := heCut.trans ((min_le_right _ _).trans (min_le_right _ _))
  have heBG := heCut.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₁ : ε < 1 := he16.trans_lt (by norm_num)
  have htime := ((bn01_between_iff hu.2 hu1 hε.1).2 (hε.2.trans_le (min_le_right _ _))).1
  have hc := (mul_pos (sub_pos.mpr hε₁) (b0Par_c_pos n hn)).ne'
  have hsB := (B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV₀ hs).1
  have huBG : uIn ∈ Ico (-U₀) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have hb := H uIn huBG V₀ hV₀ Ωb rb φb hs hcenter ε ⟨hε.1,heBG⟩
  have htrace (u : ℝ) (hu : u ∈ Icc uIn (uEps ε)) :
      |partialU (b0D uIn) (rb ∘ toUV n) (u,vCurveEps c Λ ε u) + 1/2| ≤ C*|u|^2 := by
    obtain ⟨_,_,_,_,_,_,_,hrow,_,_⟩ := hb u hu
    exact hrow
  have hpos (p : ℝ × ℝ) (hp : p ∈ S) : 0 < rε p :=
    (div_pos (abs_pos.mpr (hp.1.2.1.trans_lt (uEps_neg hε.1)).ne) hB).trans_le (hsize p hp)
  refine firstStrip_bondi_incoming_radius_nonpos hΛ hε.1 hc htime hA.le hC.le
    (le_min (huAbs.trans (hUhalf.trans (by norm_num))) (huAbs.trans hUsmall))
    heSmall hsol hD hpos htrace ?_
  intro u hu
  let p := (u,vCurveEps c Λ ε u)
  have huNeg := hu.2.trans_lt (uEps_neg hε.1)
  have hp : p ∈ S :=
    ⟨⟨hu.1,hu.2,le_rfl,(vCurveEps_neg c Λ ε u hΛ hc huNeg).le⟩,
      (rr64bW_curveStrictMono hΛ hc).monotoneOn huNeg.le (uEps_neg hε.1).le hu.2⟩
  have hchart := (firstStrip_differences_eq_physical hn hΛ hε.1 hε₁ htime hDB hD
    (hsB.2.2.2.1.differentiableOn (by norm_num))
    (hsol.2.2.2.1.differentiableOn (by norm_num)) hp).1
  let z := toUV n p
  have hz : z ∈ T := ⟨p,hp,rfl⟩
  have heq : EqOn ((rb ∘ toUV n) ∘ inv) rb T := by
    rintro _ ⟨q,hq,rfl⟩
    have hv := hq.2.trans_lt (vCurveEps_neg c Λ ε _ hΛ hc (uEps_neg hε.1))
    change rb (toUV n (q.1,b0vOfV n (b0Vchart n q.2))) = _
    rw [b0vOfV_b0Vchart hn hv, Prod.mk.eta]
  change partialU T (rε ∘ inv) z - partialU T ((rb ∘ toUV n) ∘ inv) z = _ at hchart
  rw [Calc.partialU_congr heq hz] at hchart
  have h := hdiff z hz
  change |partialU T (rε ∘ inv) z - partialU T rb z| ≤ A * ε * |u|^(2-θ) at h
  rw [hchart] at h
  have hU1 : |u| ≤ 1 := by
    rw [abs_of_neg huNeg]
    linarith only [hu.1, show -U ≤ uIn from ‹uIn ∈ Ico (-U) 0›.1, hUhalf]
  exact h.trans ((mul_le_mul_of_nonneg_left
    (Real.rpow_le_one (abs_nonneg u) hU1 (sub_nonneg.mpr hθsmall))
    (mul_nonneg hA.le hε.1.le)).trans_eq (mul_one _))

end CriticalCollapse.Cond
