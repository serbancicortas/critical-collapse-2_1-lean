module

public import CriticalCollapse.Proofs.BnChainA.FixedConeRegionIDirect
public import CriticalCollapse.Proofs.BnChainA.SourceConeMinimum

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set B0 Elem NCData Rrx294 GammaCe RrChainA

/-- Graph node BNASM-C0, qualitative Region-I application on the ambient
old-V source domain.
The centre datum and the radius wave equation supply the native lower
bound internally. Equality of the source radius representations transports
it directly to the ambient solution, including the closed cone endpoints.
No quantitative Region-I bootstrap or transformed-domain solution is an
input. This is support for the actual-family application, not existence
of either source representation. -/
theorem bnasmC0_regionI_ambient_from_centre {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∀ uIn : ℝ, -1 ≤ uIn → uIn < 0 →
    ∃ εStar > 0, ∃ cI > 0,
    ∀ ε ∈ Ioo 0 εStar, ∀ c : ℝ,
    c^2=(2*(n:ℝ)-1)/(2*(n:ℝ)) →
    uIn ≤ uEps ε → uIn < vCurveEps c Λ ε uIn →
    ∀ B : ℝ, 0 ≤ B →
    ∀ (a : ℝ → ℝ) (ΩI rI φI Ω r φ : ℝ × ℝ → ℝ),
    let RI := regionIEps uIn (uEps ε) c Λ ε
    let D := bndRetainedOldV n uIn (uEps ε) B
    IsDoubleNullSolution 3 Λ RI ΩI rI φI →
    HasCenterData RI a ΩI rI φI →
    IsDoubleNullSolution 3 Λ D Ω r φ →
    (∀ p ∈ RI, r (toUV n p)=rI p) →
    ∀ V : ℝ, V < 0 → (uIn,inverseOutgoingChart n V) ∈ RI →
      cI ≤ partialV D r (uIn,V) := by
  intro uIn hu1 hu0
  obtain ⟨cap,hcap,hcap16,native⟩ :=
    bnasmC0_regionI_native_from_centre hn hΛ uIn hu1 hu0
  obtain ⟨cI,hcI,coefficient⟩ :=
    bnasmC0_regionI_source_coefficient hn hΛ uIn hu1 hu0
  refine ⟨cap,hcap,cI,hcI,?_⟩
  intro ε hε c hc htime horder B hB a ΩI rI φI Ω r φ RI D hsI center hs same V hVneg hV
  have hn1 : 1 ≤ n := by omega
  have hε16 : ε ≤ 1/16 := hε.2.le.trans hcap16
  have hparam := Ria279.r63b3srcClipped_epsParameters8 hn hΛ hc hε.1.le hε16
  have hpar := (Riabc272.riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparam
  have hce : cEps c ε ≠ 0 := by
    intro hz
    have hh := hpar.1
    simp only [hz] at hh
    norm_num at hh
  have hcurve : vCurveEps c Λ ε uIn < 0 :=
    vCurveEps_neg c Λ ε uIn hΛ hce hu0
  let lo := b0Vchart n uIn
  let hi := b0Vchart n (vCurveEps c Λ ε uIn)
  have hwidth : lo < hi := (b0Vchart_lt_iff hn1 hu0 hcurve).2 horder
  have hhi : hi < 0 := b0Vchart_neg hcurve
  have hinvneg : inverseOutgoingChart n V < 0 := hV.2.2.2.trans_lt hcurve
  have hback : b0Vchart n (inverseOutgoingChart n V)=V := by
    rw [inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn1 hVneg]
  have hW (W : ℝ) (hm : W ∈ Icc lo hi) :
      (uIn,inverseOutgoingChart n W) ∈ RI := by
    have hW0 : W < 0 := hm.2.trans_lt hhi
    have hv0 : inverseOutgoingChart n W < 0 := by
      rw [inverseOutgoingChart_eq_b0vOfV]
      exact b0vOfV_neg hW0
    have he : b0Vchart n (inverseOutgoingChart n W)=W := by
      rw [inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn1 hW0]
    refine ⟨le_rfl,htime,?_,?_⟩
    · exact (b0Vchart_le_iff hn1 hu0 hv0).mp (by rw [he]; exact hm.1)
    · exact (b0Vchart_le_iff hn1 hv0 hcurve).mp (by rw [he]; exact hm.2)
  have heW (W : ℝ) (hm : W ∈ Icc lo hi) :
      toUV n (uIn,inverseOutgoingChart n W)=(uIn,W) := by
    simp only [toUV,inverseOutgoingChart_eq_b0vOfV,
      b0Vchart_b0vOfV hn1 (hm.2.trans_lt hhi)]
  have hWD (W : ℝ) (hm : W ∈ Icc lo hi) : (uIn,W) ∈ D :=
    ⟨le_rfl,htime,hm.1,(hm.2.trans hhi.le).trans hB⟩
  have cov := bnasmC0_closed_cone_covariance hwidth hW hWD
    (fun W hm => hsI.2.2.2.1.differentiableOn (by norm_num) _ (hW W hm))
    (fun W hm => hs.2.2.2.1.differentiableOn (by norm_num) _ (hWD W hm))
    (fun W _ => inverseOutgoingChart_hasDerivAt n W)
    (fun W hm => by
      have hh := same _ (hW W hm)
      rw [heW W hm] at hh
      exact hh)
  have hRange : V ∈ Icc lo hi := by
    constructor
    · have hh := (b0Vchart_le_iff hn1 hu0 hinvneg).2 hV.2.2.1
      rwa [hback] at hh
    · have hh := (b0Vchart_le_iff hn1 hinvneg hcurve).2 hV.2.2.2
      rwa [hback] at hh
  have hcoef := coefficient c ε (inverseOutgoingChart n V) hc hε.1.le hε16 hV
  rw [hback] at hcoef
  rw [cov V hRange]
  apply hcoef.trans
  calc
    outgoingJacobian n V/4 = outgoingJacobian n V*(1/4) := by ring
    _ ≤ outgoingJacobian n V*partialV RI rI (uIn,inverseOutgoingChart n V) :=
      mul_le_mul_of_nonneg_left
        ((by norm_num : (1/4:ℝ) ≤ 1/2).trans
          (native ε hε c hc a ΩI rI φI hsI center _ hV))
        (outgoingJacobian_pos hn1 hVneg).le

/-- Graph node BNASM-C0, actual four-piece cone minimum with the Region-I
quantitative input discharged. Its bound follows
from qualitative source solution/centre data and equality of the radius
representations. Only the first-strip, second-strip and exterior analytic
lower rows remain. Constants precede epsilon, the moving exterior cutoff
and all fields. This support theorem does not replace those three full
regional predecessors by named fragments, or claim their realization. -/
theorem bnasmC0_source_cone_minimum_from_centre {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∀ uIn : ℝ, -1 ≤ uIn → uIn < 0 →
    ∀ vStar V0 cS c₂ c₃ : ℝ,
    uIn ≤ vStar → vStar < 0 → 0 ≤ V0 →
    0 < cS → 0 < c₂ → 0 < c₃ →
    let H := bnc01CommonCoordinate n vStar
    let A := b0VGamma n uIn
    let G := Function.invFunOn H (Icc A V0)
    ∃ εStar > 0, ∃ c₀ > 0,
    ∀ ε ∈ Ioo 0 εStar, ∀ c : ℝ,
    c^2=(2*(n:ℝ)-1)/(2*(n:ℝ)) →
    uIn < uEps ε → uIn < vCurveEps c Λ ε uIn →
    ∀ B ∈ Icc (0:ℝ) V0,
    let T := Icc A B
    let Tξ := Icc uIn (H B)
    let M := epsilonVSeam n c Λ ε
    let D := bndRetainedOldV n uIn (uEps ε) B
    let RI := regionIEps uIn (uEps ε) c Λ ε
    ∀ (a : ℝ → ℝ) (ΩI rI φI Ω r φ : ℝ × ℝ → ℝ),
    IsDoubleNullSolution 3 Λ RI ΩI rI φI →
    HasCenterData RI a ΩI rI φI →
    IsDoubleNullSolution 3 Λ D Ω r φ →
    (∀ p ∈ RI, r (toUV n p)=rI p) →
    (∀ V ∈ T, b0Vchart n (vCurveEps c Λ ε uIn) ≤ V → V ≤ M →
      cS ≤ partialV D r (uIn,V)) →
    (∀ V ∈ T ∩ Icc M 0, c₂ ≤ partialV D r (uIn,V)) →
    (∀ V ∈ T ∩ Icc 0 B, c₃ ≤ partialV D r (uIn,V)) →
    (∀ V ∈ T, c₀ ≤ partialV D r (uIn,V)) ∧
    (∀ ξ ∈ Tξ, c₀ ≤ derivWithin (fun y => r (uIn,G y)) Tξ ξ) := by
  intro uIn hu1 hu0 vStar V0 cS c₂ c₃ hu hvStar hV0 hcS hc₂ hc₃ H A G
  obtain ⟨cap,hcap,cI,hcI,regionI⟩ :=
    bnasmC0_regionI_ambient_from_centre hn hΛ uIn hu1 hu0
  have hbc : b0c n ≠ 0 := (b0Par_c_pos n hn).ne'
  obtain ⟨c₀,hc₀,minimum⟩ := bnasmC0_actual_source_cone_minimum
    (by omega : 1 ≤ n) hΛ (c := b0c n) hbc
    hu hvStar hV0 hcI hcS hc₂ hc₃ (εStar := cap)
  refine ⟨min cap 1,lt_min hcap zero_lt_one,c₀,hc₀,?_⟩
  intro ε hε c hc htime horder B hB T Tξ M D RI a ΩI rI φI Ω r φ hsI center hs same rowS row₂ row₃
  have hεcap : ε ∈ Ioo 0 cap := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have hcSq : c^2=(b0c n)^2 := hc.trans (b0c_sq_eq n hn).symm
  have hcurve : vCurveEps c Λ ε = vCurveEps (b0c n) Λ ε := by
    funext u
    unfold vCurveEps zEps alphaEps
    simp only [cEps,mul_pow,hcSq]
  have hM : epsilonVSeam n c Λ ε=epsilonVSeam n (b0c n) Λ ε := by
    change b0Vchart n (vCurveEps c Λ ε (uEps ε)) =
      b0Vchart n (vCurveEps (b0c n) Λ ε (uEps ε))
    rw [hcurve]
  have lowerI := regionI ε hεcap c hc htime.le horder B hB.1
    a ΩI rI φI Ω r φ hsI center hs same
  apply minimum ε hε htime B hB Ω r φ hs
  · intro V _ hVM hRI
    have hMneg : epsilonVSeam n (b0c n) Λ ε < 0 := by
      change b0Vchart n (vCurveEps (b0c n) Λ ε (uEps ε)) < 0
      exact b0Vchart_neg (vCurveEps_neg (b0c n) Λ ε (uEps ε) hΛ
        (mul_ne_zero (sub_ne_zero.mpr (by linarith [hε.2.trans_le (min_le_right cap 1)])) hbc)
        (uEps_neg hε.1))
    exact lowerI V (hVM.trans_lt hMneg) (by
      simpa only [regionIEps,hcurve] using hRI)
  · simpa only [← hM,← hcurve] using rowS
  · simpa only [← hM] using row₂
  · exact row₃

end CriticalCollapse.BnChainA
