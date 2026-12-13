module

public import CriticalCollapse.Proofs.RrChainD.FirstStripClosedPastLapse
public import CriticalCollapse.Proofs.EpsChainB.FirstStripLapseError
public import CriticalCollapse.Proofs.EpsChainB.PerturbedIndexWindow
public import CriticalCollapse.Proofs.EpsChainB.RealScalarWeight
public import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.Rii283.XiData

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set MeasureTheory DoubleNull NCData Riixi300 Elem EpsChainB

/-- RR-64-B1 (RR64B-CLOSE §3.3). The A3 lapse improvement
on a covered backward past uses the actual closed matching interval.
Only that interval is needed for the normalized lapse and its
within-domain derivatives. The curve-data constant precedes the cutoffs. -/
theorem rr64b1_coveredLapseImprovement_uniform (n c Λ A M G B : ℝ)
    (hn : 4 ≤ n) (hc : c^2 = 1-1/(2*n)) (hΛ : Λ < 0)
    (hA : 0 < A) (hM : 0 < M) (hG : 0 ≤ G) (hB : 0 ≤ B) :
    ∃ U > 0, ∃ E₀ > 0, ∃ C > 0,
    ∀ eps ∈ Ioo (0:ℝ) E₀, ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let t := uEps eps
      let d := cEps c eps
      let α := alphaC d
      let Full := {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps t}
      ∀ {S D : Set (ℝ × ℝ)}, S ⊆ Full → S ⊆ D →
      (∀ p ∈ S, regionIIBootXi d Λ uIn p.1 p.2 ⊆ S) →
      uIn < t → MapsTo Prod.fst D (Icc uIn t) →
      (∀ u ∈ Icc uIn t, (u,vCurve d Λ u) ∈ D) →
      let γ := Model2.renormLapse D Ω r
      IsDoubleNullSolution 2 Λ D Ω r φ →
      (∀ u ∈ Icc uIn t, let v := vCurve d Λ u
        |(Model2.renormDvPhi D r φ (u,v))^2 * partialV D r (u,v) -
          (d^2 / |v|)| ≤ A*(|u|^(2-α)*|v|^(-1:ℝ)) ∧
        |r (u,v)-(v-u)/2| ≤ A*|u|^(3:ℕ) ∧
        |Real.log (Ω (u,v) / partialV D r (u,v)) -
          (Real.log 2 - 2 * d^2 * Real.log (4 * Real.sqrt (v/u)))| ≤ A*|u|^(2-α) ∧
        |partialV D r (u,v)-1/2| ≤ A*|u|^(2-α)) →
      (∀ q ∈ S, 0 < partialV D r q ∧
        |r q-|q.1|/2| ≤ M*|q.1|^(d^2+2) ∧
        γ q ≤ M*(|q.2|^(d^2)*|q.1|^(-d^2)+|q.1|^2)⁻¹ ∧
        Ω q ≤ G*|q.1|^(d^2)*|q.2|^(-d^2)) →
      (∀ q ∈ S, (∫ x in q.1..uCurve d Λ q.2, ∫ w in vCurve d Λ x..q.2,
        |partialU D φ (x,w)*partialV D φ (x,w)|) ≤ B*|q.1|^(2-α)) →
      ∀ p ∈ S, |γ p/gammaA d Λ p-1| ≤ C*|p.1|^(2-α) := by
  have hn₀ : 0 < n := by linarith only [hn]
  let H := max 1 (|Λ|^2)
  let N := M*|Λ|/2+1
  let CI := max (3*A+2*A*N+4*(max M (H/2+A))*N) (max (|Λ|/2) 1)
  let T := 2*n
  let CJ := CI*(T+G*H*T+B)
  let C := 2*(2*CJ+A)
  have hH : 1 ≤ H := le_max_left _ _
  have hH₀ := one_pos.trans_le hH
  have hCI : 0 < CI := one_pos.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  have hCJ : 0 < CJ := by dsimp only [CJ,T]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  let δ := min 1 (min (1/(4*A)) (1/(2*CJ+A)))
  have hδ : 0 < δ := lt_min one_pos (lt_min (by positivity) (by positivity))
  let U := min H⁻¹ (min (1/(4*M)) (δ^n))
  have hU : 0 < U := lt_min (inv_pos.mpr hH₀) (lt_min (by positivity) (Real.rpow_pos_of_pos hδ _))
  obtain ⟨E₀,hE₀,_,HE⟩ := firstStrip_perturbedIndexWindow n hn
  refine ⟨U,hU,E₀,hE₀,C,hC,?_⟩
  intro eps he uIn hu Ω r φ t d α Full S D hS hSD hPast hIn hMap hCurve γ hSol hTrace hBoot hScalar p hp
  obtain ⟨ha,ha₁,_,hmHi,_⟩ := HE c hc eps ⟨he.1.le,he.2.le⟩
  let m := 1/(2*(1-d^2))
  have hm : 0 < m := by dsimp only [m]; positivity
  have hd : 0 < d^2 := (by norm_num : (0:ℝ)<3/4).trans_le ha
  have hdn := sq_pos_iff.mp hd
  have ht := uEps_neg he.1
  have hCap : vCurveEps c Λ eps t < 0 := vCurveEps_neg c Λ eps t hΛ hdn ht
  have hK : Riid288.curveK d Λ ≤ H :=
    (firstStrip_curveCoefficient_uniform (eps := eps) hΛ ha).2
  have hGap : (1-d^2)⁻¹ ≤ T := by
    have hEq : (1-d^2)⁻¹ = 2*m := by dsimp only [m]; field_simp
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hmHi (by norm_num)
  have hβ := sub_pos.mpr (RiiX2.regionAlpha_lt_two hd ha₁)
  have hBetaGap : n⁻¹ ≤ 2-α := by
    have hMGap : (2*n)⁻¹ ≤ 1-d^2 := by
      have hInv := inv_anti₀ (inv_pos.mpr (sub_pos.mpr ha₁)) hGap
      simpa only [T,inv_inv] using hInv
    have hNId : n⁻¹ = 2*(2*n)⁻¹ := by field_simp
    rw [hNId]
    change 2*(2*n)⁻¹ ≤ 2-d^2*(d^2+1)
    nlinarith only [hMGap,mul_nonneg (sub_nonneg.mpr ha₁.le) hd.le]
  have hSize {x : ℝ} (hx : x ∈ Ico uIn 0) : |x| ≤ U := by
    rw [abs_of_neg hx.2]
    exact neg_le.mp (hu.1.trans hx.1)
  have hUnit {x : ℝ} (hx : x ∈ Ico uIn 0) : |x| ≤ 1 :=
    (hSize hx).trans ((min_le_left _ _).trans (inv_le_one_of_one_le₀ hH))
  have hSmall {x : ℝ} (hx : x ∈ Ico uIn 0) : |x|^(2-α) ≤ δ := calc
    _ ≤ |x|^(n⁻¹) := Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hx.2.ne) (hUnit hx) hBetaGap
    _ ≤ (δ^n)^(n⁻¹) := Real.rpow_le_rpow (abs_nonneg x)
      ((hSize hx).trans ((min_le_right _ _).trans (min_le_right _ _))) (inv_nonneg.mpr hn₀.le)
    _ = δ := by rw [← Real.rpow_mul hδ.le,mul_inv_cancel₀ hn₀.ne',Real.rpow_one]
  have hSmallA {x : ℝ} (hx : x ∈ Ico uIn 0) : A*|x|^(2-α) ≤ 1/4 := by
    calc
      _ ≤ A*(1/(4*A)) := mul_le_mul_of_nonneg_left
        ((hSmall hx).trans ((min_le_right _ _).trans (min_le_left _ _))) hA.le
      _ = _ := by field_simp
  have hRegion (q : ℝ × ℝ) (hq : q ∈ S) : q ∈ regionII d Λ uIn :=
    Eps290.regionIIEps_mem_regionII ht (hS hq).1 ((hS hq).2.trans_lt hCap)
  have hTime {x : ℝ} (hx : x ∈ Icc uIn t) : x ∈ Ico uIn 0 :=
    ⟨hx.1,hx.2.trans_lt ht⟩
  have hCurveSlope (x : ℝ) (hx : x ∈ Icc uIn t) : 0 < partialV D r (x,vCurve d Λ x) := by
    exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/4)
      (by linarith only [(abs_le.mp (hTrace x hx).2.2.2).1,hSmallA (hTime hx)])
  have hRad (q : ℝ × ℝ) (hq : q ∈ S) : 0 < r q := by
    have hqI : q.1 ∈ Ico uIn 0 := ⟨(hRegion q hq).1,(hRegion q hq).2.1⟩
    have hX := abs_pos.mpr hqI.2.ne
    have hPow := Real.rpow_le_rpow_of_exponent_ge hX (hUnit hqI)
      (show 1 ≤ d^2+1 by linarith only [hd])
    rw [Real.rpow_one] at hPow
    have hSmallR : M*|q.1|^(d^2+1) ≤ 1/4 := calc
      _ ≤ M*(1/(4*M)) := mul_le_mul_of_nonneg_left
        ((hPow.trans (hSize hqI)).trans ((min_le_right _ _).trans (min_le_left _ _))) hM.le
      _ = _ := by field_simp
    have hErr := (abs_le.mp (hBoot q hq).2.1).1
    rw [show d^2+2 = (d^2+1)+1 by ring,Real.rpow_add_one hX.ne',← mul_assoc] at hErr
    linarith only [hX,hErr,mul_le_mul_of_nonneg_right hSmallR hX.le]
  let ξ := fun q : ℝ × ℝ => γ q / γ (q.1,vCurve d Λ q.1)
  let I := fun q : ℝ × ℝ => (ξ q-1)*|q.1|^(1-α)-(d^2+α)/|q.1| -
    partialU D (fun z => Real.log (ξ z)) q
  have hJ (q : ℝ × ℝ) (hq : q ∈ S) :
      |∫ x in uCurve d Λ q.2..q.1, -I (x,q.2)| ≤ CJ*|q.1|^(2-α) := by
    have hP := hPast q hq
    have hSub : regionIIBootXi d Λ uIn q.1 q.2 ⊆ D := fun z hz => hSD (hP hz)
    have hCΩ := hSol.2.2.1.continuousOn.mono hSub
    have hφ := hSol.2.2.2.2.1
    have hCu := (contDiffOn_partialU (n := 1) hφ hSol.2.1).continuousOn.mono hSub
    have hCv := (contDiffOn_partialV (n := 1) hφ hSol.2.1).continuousOn.mono hSub
    have hError := rr64b1_closedPastLapseError ha ha₁ hΛ hA hM hK ht hIn (hRegion q hq)
      hSub hSol hMap hCurve hCurveSlope
      (fun x hx => ⟨(hTrace x hx).1,(hTrace x hx).2.1,(hTrace x hx).2.2.1⟩) (fun z hz => hRad z (hP hz))
      (fun z hz => (hBoot z (hP hz)).1)
      (fun z hz => ⟨hUnit (hTime (hMap (hSub hz))),hSmallA (hTime (hMap (hSub hz))),
        (hBoot z (hP hz)).2.1,(hBoot z (hP hz)).2.2.1⟩)
    exact firstStrip_realPrimitiveBound hd ha₁ hΛ hH hK hGap hG hCI.le (hRegion q hq)
      (hUnit (hTime (hMap (hSD hq)))) hCΩ (hCu.mul hCv).abs hError.1
      (fun z hz => (hBoot z (hP hz)).2.2.2) hError.2 (hScalar q hq)
  have hP := hPast p hp
  have hSub : regionIIBootXi d Λ uIn p.1 p.2 ⊆ D := fun z hz => hSD (hP hz)
  have hreg := hRegion p hp
  have hs : uCurve d Λ p.2 < 0 := xi_uCurve_neg_of_neg hdn hΛ hreg.2.2.2
  have hps := (xi_vCurve_le_iff_le_uCurve hdn hΛ hreg.2.1 hreg.2.2.2).1 hreg.2.2.1
  have hCorner : p ∈ regionIIBootXi d Λ uIn p.1 p.2 := ⟨hreg,le_rfl,hps,le_rfl⟩
  have hLine := A3g306.mem_regionIIBootXi_slice hdn hΛ (show (p.1,p.2) ∈ _ from hreg) hCorner
  obtain ⟨hJC,hL,hEq⟩ := rr64b1_closedPastLapseQuadrature hd ha₁ hΛ ht hIn
    (show (p.1,p.2) ∈ _ from hreg) hSub hSol hMap hCurve hCurveSlope
      (fun x hx => (hTrace x hx).2.2.1)
      (fun z hz => hRad z (hP hz)) (fun z hz => (hBoot z (hP hz)).1)
  have hγ : 0 < γ p := div_pos (hSol.2.2.2.2.2.1 p (hSD hp)) (hBoot p hp).1
  have hSmallJ : (2*CJ+A)*|p.1|^(2-α) ≤ 1 := calc
    _ ≤ (2*CJ+A)*(1/(2*CJ+A)) := mul_le_mul_of_nonneg_left
      ((hSmall (hTime (hMap (hSD hp)))).trans
        ((min_le_right _ _).trans (min_le_right _ _))) (by positivity)
    _ = _ := by field_simp
  exact RrChainC.rr64b1_gammaFromQuadrature hΛ hreg.2.1 hreg.2.2.2 hCJ.le hA.le hγ hβ hps hs
    hJC (fun x hx => hJ (x,p.2) (hP (hLine hx))) hL hSmallJ hEq

end CriticalCollapse.RrChainD
