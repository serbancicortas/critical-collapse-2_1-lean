module

public import CriticalCollapse.Proofs.RrChainA.ClippedConeWeightedScalar
public import CriticalCollapse.Proofs.RrChainA.ClippedIncomingTransport

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GammaCe GarfExact NCData Elem Ri211 Rij276 CentreExt

/-- R63B-4 K1e. The incoming segment terminates at the centre below
the seam and at the prescribed outgoing cone above it. The source
T2-4 estimate is applied to the latter endpoint. The earlier C0 and
weighted-wave estimates are analytic inputs to this component of K1. -/
theorem r63b4_incomingScalarOnRegion {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ B > 0, ∃ U > 0, ∃ epsB > 0, epsB ≤ 1/16 ∧
      ∀ c eps uIn : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
      0 < eps → eps ≤ epsB → uIn < 0 → |uIn| ≤ U →
      let a := uEps eps
      let top := vCurveEps c Λ eps a
      let G := regionIEps uIn a c Λ eps
      let ce := cEps c eps
      let δ := (1-ce^2)*(3+2*ce^2)/2
      ∀ D : NonCollapsingSolutionData a top eps Λ,
        D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn →
        D.domainEps = G →
        HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
        HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps →
        let r := D.radiusEps
        let f := fun q => D.phiEps q-phi ce q
        let W := weightedScalar r D.phiEps ce
        ∀ A ≥ 0, (∀ p ∈ G, (p.2-p.1)/4 ≤ r p ∧ r p ≤ 3*(p.2-p.1)/4 ∧
          |partialV G r p| ≤ 3/4 ∧ |f p| ≤ A*|p.1|^δ*r p) →
        (∀ p ∈ G, p.1 < p.2 → |partialU G (partialV G W) p| ≤
          A*(Real.sqrt (r p)*(|p.1|/|p.2|)^(ce^2)+|p.1|^δ/Real.sqrt (r p))) →
        ∀ p ∈ G, |partialV G W p| ≤
          (B+8*A)*Real.sqrt (r p)*(|p.1| *(|p.1|/|p.2|)^(ce^2)+|p.1|^δ) := by
  obtain ⟨B,hB,U,hU,e,he,he16,H⟩ := r63b4_coneWeightedScalarBound hn hΛ
  refine ⟨B,hB,U,hU,e,he,he16,?_⟩
  intro c eps uIn hc heps hcut hu hUC a top G ce δ D hD hDG hd hdc r f W A hA hRows hWave p hp
  obtain ⟨hc0,hc1⟩ := rrP_sourceParameterBounds hn hc
  have hShift := Rrx294.rrP_parameterShifts hc0 hc1 heps.le (hcut.trans he16)
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have hδ : 0 ≤ δ := by
    dsimp [δ]
    positivity [sub_nonneg.mpr (hShift.2.2.2.2.1.trans hc1.le)]
  have ha : a < 0 := uEps_neg heps
  have hG0 : G ⊆ D0 := fun q hq =>
    ⟨hq.2.2.1,hq.2.2.2.trans_lt (vCurveEps_neg c Λ eps q.1 hΛ hce (hq.2.1.trans_lt ha))⟩
  have hmono (x y : ℝ) (hxy : x ≤ y) (hy : y < 0) :
      vCurveEps c Λ eps x ≤ vCurveEps c Λ eps y := by
    rw [rrP_curveFormula hce,rrP_curveFormula hce]
    have hxy' : |y| ≤ |x| := by rw [abs_of_neg hy,abs_of_neg (hxy.trans_lt hy)]; exact neg_le_neg hxy
    have hK : 0 ≤ curveCoeffEps c Λ eps := by 
      unfold curveCoeffEps
      exact mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg (abs_nonneg _) _)
    have hpow := Real.rpow_le_rpow (abs_nonneg y) hxy' (by positivity : 0 ≤ ce^2+2)
    exact neg_le_neg (mul_le_mul_of_nonneg_left hpow hK)
  let b := min p.2 a
  have hub : p.1 ≤ b := le_min hp.2.2.1 hp.2.1
  have hbv : b ≤ p.2 := min_le_left _ _
  have hseg (s : ℝ) (hs : s ∈ Icc p.1 b) : (s,p.2) ∈ G :=
    ⟨hp.1.trans hs.1,hs.2.trans (min_le_right _ _),hs.2.trans hbv,
      hp.2.2.2.trans (hmono p.1 s hs.1 ((hs.2.trans (min_le_right _ _)).trans_lt ha))⟩
  have hs := D.solutionEps
  rw [hDG] at hs
  have hr : ContDiffOn ℝ 2 r G := hs.2.2.2.1.of_le (by norm_num)
  have hf : ContDiffOn ℝ 2 f G :=
    (hs.2.2.2.2.1.of_le (by norm_num)).sub (((garfExact_smooth ce).2.of_le (by norm_num)).mono hG0)
  have hzero (q : ℝ × ℝ) (hq : q ∈ G) (hz : r q = 0) : f q = 0 := by
    have hqC : q.1 = q.2 := (hdc.1 q hq).2.mp hz
    have hq0 := (hG0 hq).1.trans_lt (hG0 hq).2
    cases q with
    | mk u v =>
      change u = v at hqC
      subst v
      dsimp [f]
      rw [(hdc.2 (u,u) hq rfl).2.1,(garfExact_centre ce u hq0).2.2.2.1]
      simp [phiCenterLog]
  let X := (|p.1|/|p.2|)^(ce^2)
  let T := |p.1| *X+|p.1|^δ
  have hEdge : |partialV G W (b,p.2)| ≤ B*Real.sqrt (r p)*T := by
    by_cases hv : p.2 ≤ a
    · have hb : b = p.2 := min_eq_left hv
      have hq := hseg b ⟨hub,le_rfl⟩
      have hz : r (b,p.2) = 0 := (hdc.1 _ hq).2.mpr hb
      change |partialV G (fun q => Real.sqrt (r q)*f q) (b,p.2)| ≤ _
      rw [sqrtProduct_partialV hs.2.1 (hr.of_le (by norm_num)) (hf.of_le (by norm_num))
        hq (hzero _ hq),hz]
      have hT : 0 ≤ T := by dsimp [T,X]; positivity
      simp only [Real.sqrt_zero,zero_mul,mul_zero,div_zero,add_zero,abs_zero]
      positivity
    · have hva : a < p.2 := lt_of_not_ge hv
      have htop := hp.2.2.2.trans (hmono p.1 a hp.2.1 ha)
      have hE := H c eps uIn top hc heps hcut hu hUC D hD hd (by simpa only [hDG] using hG0) p hp hva htop
        (r p) (hRows p hp).1
      have hWeight : |p.1| *((|p.1|/|p.2|)^(ce^2)) = |p.1|^(ce^2+1)*|p.2|^(-ce^2) := by
        rw [Real.div_rpow (abs_nonneg _) (abs_nonneg _),Real.rpow_neg (abs_nonneg _),
          Real.rpow_add (abs_pos.mpr ((hG0 hp).1.trans_lt (hG0 hp).2).ne),Real.rpow_one]
        ring
      simpa only [b,min_eq_right hva.le,T,X,hWeight,hDG,ce,δ,W] using hE
  have hBound := r63b4_incomingWeightedScalar hub hbv (hG0 hp).2 (sq_nonneg ce) hδ hA
    (by norm_num : 0 ≤ (3:ℝ)/4) hs.2.1 hr hf hseg (fun s hs' => by
      obtain ⟨hlo,hhi,hV,hval⟩ := hRows (s,p.2) (hseg s hs')
      exact ⟨hlo,hhi,hval,hV⟩) hzero
    (fun s hs' => hWave (s,p.2) (hseg s ⟨hs'.1.le,hs'.2.le⟩) (hs'.2.trans_le hbv))
  have hMain := hBound.trans (add_le_add hEdge le_rfl)
  have hTerm : 0 ≤ A*Real.sqrt (r p)*|p.1| *X := by dsimp [X]; positivity
  dsimp only [T] at hMain
  change |partialV G W p| ≤ _
  change |partialV G W p| ≤ _ at hMain
  change _ ≤ (B+8*A)*Real.sqrt (r p)*(|p.1| *X+|p.1|^δ)
  nlinarith only [hMain,hTerm]

end CriticalCollapse.RrChainA
