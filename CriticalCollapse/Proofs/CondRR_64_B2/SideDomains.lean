module

public import CriticalCollapse.Proofs.CondRR_64_B2.ChartAgreement
public import CriticalCollapse.Proofs.EpsChainB.PowerChartSolution
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.Cond

open Set NCData Elem EpsChainB RrChainA RrChainB RrChainC Rrx294
open scoped Topology

set_option autoImplicit false

/-- The power image of the first strip is convex, with unique within
derivatives and a dense interior. -/
theorem rr64B2_firstStripPowerGeometry {c Λ uIn eps : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hIn : uIn < uEps eps)
    (ha₀ : 3/4 ≤ (cEps c eps)^2) (ha₁ : (cEps c eps)^2 < 1) :
    let b := 1-(cEps c eps)^2
    let P := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let T := P '' firstStrip c Λ uIn eps
    Convex ℝ T ∧ UniqueDiffOn ℝ T ∧ T ⊆ closure (interior T) := by
  intro b P T
  have ht := uEps_neg he
  have hd : cEps c eps ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  obtain ⟨hK,_⟩ := firstStripPower_coefficient_uniform (c := c) (eps := eps) hΛ ha₀ ha₁
  have hβ := (Riid288.curveC_exponents ha₀ ha₁).2.1
  have hβ₁ : 2-alphaC (cEps c eps) ≤ 1 := by
    change 2-(cEps c eps)^2*((cEps c eps)^2+1) ≤ 1
    nlinarith only [ha₀,sq_nonneg ((cEps c eps)^2-(3/4:ℝ))]
  have hEq : T = {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ uEps eps ∧
    -((curveCoeffEps c Λ eps)^b*|p.1|^(2-alphaC (cEps c eps))) ≤ p.2 ∧
    p.2 ≤ -((curveCoeffEps c Λ eps)^b*|uEps eps|^(2-alphaC (cEps c eps)))} :=
    firstStripPower_eq_realFirstStrip hΛ hd ha₁ ht
  rw [hEq]
  have hData := realFirstStrip_calculus hIn ht hK hβ hβ₁
  exact ⟨hData.1,hData.2.2.1,hData.2.2.2⟩

/-- The C³ physical union solution restricts and reparametrizes to the
exact power-domain solution needed by the side chain rules. -/
theorem rr64B2_powerSolution_of_physicalUnion {c Λ uIn eps : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hIn : uIn < uEps eps)
    (ha₀ : 3/4 ≤ (cEps c eps)^2) (ha₁ : (cEps c eps)^2 < 1)
    {G : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ (G ∪ firstStrip c Λ uIn eps) Ω r φ) :
    let b := 1-(cEps c eps)^2
    let P := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let T := P '' firstStrip c Λ uIn eps
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    IsDoubleNullSolution 3 Λ T (fun q => Ω (w q)/(b*(-(w q).2)^(b-1))) (r ∘ w) (φ ∘ w) := by
  intro b P T w
  let B := firstStrip c Λ uIn eps
  have hb : 0 < b := sub_pos.mpr ha₁
  have hd : cEps c eps ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have hEnd : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps _ hΛ hd (uEps_neg he)
  have hNeg (p : ℝ × ℝ) (hp : p ∈ B) : p.2 < 0 := hp.2.trans_lt hEnd
  have hT : UniqueDiffOn ℝ T := (rr64B2_firstStripPowerGeometry hΛ he hIn ha₀ ha₁).2.1
  have hNegT : ∀ q ∈ T, q.2 < 0 := by
    rintro _ ⟨p,hp,rfl⟩
    exact (negativePowerChart_diffeomorphism hb 1).mapsTo (hNeg p hp)
  have hW (p : ℝ × ℝ) (hp : p ∈ B) : w (P p) = p :=
    Prod.ext rfl (negativePowerChart_inverse hb.ne' (hNeg p hp))
  have hImage : w '' T = B := by
    rw [show T = P '' B from rfl, image_image]
    exact (image_congr (fun p hp => hW p hp)).trans (image_id B)
  have hB : UniqueDiffOn ℝ B := hImage ▸
    (negativePowerChart_nullReparam (inv_pos.mpr hb) hNegT 2).uniqueDiffOn_image (by norm_num) hT
  exact (negativePowerChart_solution_iff hb hNeg 3).2
    (Model2.isDoubleNullSolution_mono hSol subset_union_right hB)

/-- The literal open and closed sides have unique within derivatives
in the power chart and remain in their corresponding label intervals. -/
theorem rr64B2_sideDomains {c Λ uIn eps z : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hIn : uIn < uEps eps)
    (ha₀ : 3/4 ≤ (cEps c eps)^2) (ha₁ : (cEps c eps)^2 < 1) :
    let B := firstStrip c Λ uIn eps
    let t := uEps eps
    let b := 1-(cEps c eps)^2
    let Q := firstStripPowerV c eps
    let σ := Q t
    let Vend := Q (epsilonSeam c Λ eps)
    let P := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let T := P '' B
    MapsTo Prod.snd T (Icc z Vend) →
    ∀ right : Bool,
      let O := if right then Ioi t else Iio t
      let I := if right then Icc σ Vend else Icc z σ
      let S := B ∩ Prod.snd ⁻¹' O
      let E := P '' S
      let D := P '' closure S
      UniqueDiffOn ℝ E ∧ UniqueDiffOn ℝ D ∧ E ⊆ D ∧ D ⊆ T ∧
        D ⊆ closure E ∧ MapsTo Prod.snd D I := by
  intro B t b Q σ Vend P T hMap right O I S E D
  have ht := uEps_neg he
  have hd : cEps c eps ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have hm : 0 < firstStripIndex c eps :=
    one_div_pos.mpr (mul_pos (by norm_num) (sub_pos.mpr ha₁))
  have hQ := FrontierSIDES.negativePowerLabel_strictMono hm
  have hQeq (v : ℝ) (hv : v < 0) : negativePowerChart b v = Q v := by
    change -(-v)^b = -|v|^(1/(2*firstStripIndex c eps))
    have hExp : 1/(2*firstStripIndex c eps) = b := firstStripPower_exponent ha₁
    rw [hExp, abs_of_neg hv]
  have hX : epsilonSeam c Λ eps < 0 := vCurveEps_neg c Λ eps _ hΛ hd ht
  have hNeg (p : ℝ × ℝ) (hp : p ∈ B) : p.2 < 0 := hp.2.trans_lt hX
  have hCurve : Continuous (vCurveEps c Λ eps) := by
    rw [show vCurveEps c Λ eps = fun u =>
      -(curveCoeffEps c Λ eps*|u|^((cEps c eps)^2+2)) from funext (rrP_curveFormula hd)]
    exact (continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr (by positivity))).neg
  have hClosed : IsClosed B := by
    have hB : B = ((Prod.fst ⁻¹' Icc uIn t) ∩
        ({p : ℝ × ℝ | vCurveEps c Λ eps p.1 ≤ p.2} ∩ {p : ℝ × ℝ | p.2 ≤ 0})) ∩
        Prod.snd ⁻¹' Iic (epsilonSeam c Λ eps) := by
      ext p
      exact and_congr_left' and_assoc.symm
    rw [hB]
    exact ((isClosed_Icc.preimage continuous_fst).inter
      ((isClosed_le (hCurve.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))).inter (isClosed_Iic.preimage continuous_snd)
  have hP : Continuous P := continuous_fst.prodMk
    (continuous_snd.neg.rpow_const (fun _ => Or.inr (sub_nonneg.2 ha₁.le))).neg
  obtain ⟨hTC, hTU, hTD⟩ := rr64B2_firstStripPowerGeometry hΛ he hIn ha₀ ha₁
  let V : Set (ℝ × ℝ) := if right then Prod.snd ⁻¹' Ioi σ else Prod.snd ⁻¹' Iio σ
  have hED : E ⊆ D := image_mono subset_closure
  have hDT : D ⊆ T := image_mono (closure_minimal inter_subset_left hClosed)
  have hDE : D ⊆ closure E := by
    rintro _ ⟨p,hp,rfl⟩
    exact mem_closure_image hP.continuousAt hp
  have hCut (p : ℝ × ℝ) (hp : p ∈ B) : p.2 ∈ O ↔ P p ∈ V := by
    cases right
    · change p.2 < t ↔ negativePowerChart b p.2 < Q t
      rw [hQeq _ (hNeg p hp)]
      exact (hQ.lt_iff_lt (hNeg p hp) ht).symm
    · change t < p.2 ↔ Q t < negativePowerChart b p.2
      rw [hQeq _ (hNeg p hp)]
      exact (hQ.lt_iff_lt ht (hNeg p hp)).symm
  have hEV : E = T ∩ V := by
    ext q
    constructor
    · rintro ⟨p,⟨hp,hO⟩,rfl⟩
      exact ⟨mem_image_of_mem P hp,(hCut p hp).1 hO⟩
    · rintro ⟨⟨p,hp,rfl⟩,hV⟩
      exact ⟨p,⟨hp,(hCut p hp).2 hV⟩,rfl⟩
  have hVOpen : IsOpen V := by
    cases right
    · exact isOpen_Iio.preimage continuous_snd
    · exact isOpen_Ioi.preimage continuous_snd
  have hVConv : Convex ℝ V := by
    cases right
    · exact (convex_Iio σ).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
    · exact (convex_Ioi σ).linear_preimage (LinearMap.snd ℝ ℝ ℝ)
  have hEC : Convex ℝ E := by rw [hEV]; exact hTC.inter hVConv
  have hEI : E ⊆ closure (interior E) := by
    rw [hEV,interior_inter,hVOpen.interior_eq]
    exact (inter_subset_inter_left _ hTD).trans hVOpen.closure_inter
  have hDU : UniqueDiffOn ℝ D := by
    intro q hq
    have hE : E.Nonempty := closure_nonempty_iff.1 ⟨q,hDE hq⟩
    have hInt : (interior E).Nonempty := closure_nonempty_iff.1 (hE.mono hEI)
    exact (uniqueDiffWithinAt_convex hEC hInt (hDE hq)).mono hED
  have hMapE : E ⊆ Prod.snd ⁻¹' I := by
    intro q hq
    have hq' : q ∈ T ∩ V := hEV ▸ hq
    have hqJ := hMap hq'.1
    cases right
    · exact ⟨hqJ.1,(show q.2 < σ from hq'.2).le⟩
    · exact ⟨(show σ < q.2 from hq'.2).le,hqJ.2⟩
  have hIClosed : IsClosed (Prod.snd ⁻¹' I : Set (ℝ × ℝ)) := by
    cases right
    · exact isClosed_Icc.preimage continuous_snd
    · exact isClosed_Icc.preimage continuous_snd
  exact ⟨hEV.symm ▸ hTU.inter hVOpen,hDU,hED,hDT,hDE,
    hDE.trans (closure_minimal hMapE hIClosed)⟩

end CriticalCollapse.Cond
