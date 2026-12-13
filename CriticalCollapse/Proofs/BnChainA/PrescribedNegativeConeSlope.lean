module

public import CriticalCollapse.Proofs.BnChainA.PrescribedSecondStripCoefficients
public import CriticalCollapse.Proofs.BnChainA.NegativeConeSlope

@[expose] public section
namespace CriticalCollapse.BnChainA

open Set B0 B0x287 BnChainB DoubleNull Elem GammaCe Geom Gcc258 LocRi191 NCData Rrx294 RrChainA RrChainC RiiEps

/-- The prescribed mixed maximal development covers the negative part of
the retained polygon through the zero seam. Its lapse is bounded there at
fixed epsilon. The initial radius slope on this entire closed cone segment
has a positive lower bound independent of epsilon, in old V and in the
common centre chart. -/
theorem bnasmC0_prescribed_negative_cone (n : ℕ) (hn : 4 ≤ n) (Λ η A : ℝ)
    (hΛ : Λ < 0) (hη : 0 < η) (hη1 : η ≤ 1/(4*(n : ℝ))) (hA : 0 < A) :
    ∃ U > 0, ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∃ c₀ > 0, ∀ V0 ∈ Ioc (0 : ℝ) 1,
      ∃ epsCap > 0, ∀ (κ : ℝ) (Ωb rb φb : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb ∧
        (∀ k : ℕ,
          ContDiffOn ℝ k (paperLapse n Ωb) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => rb (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φb (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0,
          rb (u,b0VGamma n u) = 0 ∧
          hawkingMass Λ (b0P n uIn V0) Ωb rb (u,b0VGamma n u) = 0 ∧
          φb (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
          partialV (b0P n uIn V0) rb (u,b0VGamma n u) /
            (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
      (∀ p ∈ regionExt uIn V0,
        κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) rb p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)) →
      HasCenterData (b0D uIn) (fun t => -b0c n*Real.log (-t))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      HasCurveCData (b0c n) Λ uIn (regionI (b0c n) Λ uIn) A (paperLapse n Ωb)
        (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      ∀ eps ∈ Ioo (0 : ℝ) epsCap,
        let c := b0c n
        let T := uEps eps
        let v := epsilonSeam c Λ eps
        ∃ vStar ∈ Ioo v 0, ∃ O R P G : ℝ → ℝ,
          O T = 1 ∧
          (∀ w ∈ Icc (b0VGamma n T) V0, R w = rb (T,w) ∧ P w = (1-eps)*φb (T,w)) ∧
          (∀ w ∈ Ico (b0VGamma n T) 0,
            G w = 2*(n : ℝ)*|w|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n w)) ∧
          let H := bnc01CommonCoordinate n vStar
          let X := H V0
          let F := Function.invFunOn H (Icc (b0VGamma n T) V0)
          let XL := fun x => (R (F x), Real.log (derivWithin F (Icc T X) x*G (F x)), P (F x))
          let a₀ := fun u => -((1-eps)*b0c n)*Real.log (-u)
          ∃ (d : BackwardDevelopment 3 Λ (kM uIn T X) (dataM uIn T X)
            centerLine a₀ (fun p => Real.exp (mixedDatum T a₀ XL p).2.1)
            (fun p => (mixedDatum T a₀ XL p).1) (fun p => (mixedDatum T a₀ XL p).2.2)),
          IsMaximalBackwardDevelopment d ∧
          kM uIn T (H 0) ⊆ d.domain ∧
          (∃ M > 0, ∀ p ∈ kM uIn T (H 0), d.lapse p ≤ M) ∧
          (∀ w ∈ Icc (b0VGamma n uIn) 0,
            c₀ ≤ partialV (bndRetainedOldV n uIn T 0) (paperChartField H d.radius) (uIn,w)) ∧
          (∀ ξ ∈ Icc uIn (H 0), c₀ ≤ partialV (kM uIn T (H 0)) d.radius (uIn,ξ)) := by
  obtain ⟨U₁,hU₁,_,_,L,hL,_,_,l,hl,rows⟩ :=
    bnasm_prescribed_secondStrip_coefficients n hn Λ η A hΛ hη hη1 hA
  obtain ⟨Klo,hKlo,Khi,hKhi,curveBounds⟩ := rrP_uniformCurveCoefficient hn hΛ
  let U := min U₁ (min 1 Khi⁻¹)
  refine ⟨U,lt_min hU₁ (lt_min one_pos (inv_pos.mpr hKhi)),?_⟩
  intro uIn hu
  have hu₁ : -1 < uIn :=
    (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans_lt hu.1
  have huK : |uIn| < Khi⁻¹ := by
    rw [abs_of_neg hu.2]
    exact (neg_lt.mp hu.1).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let c₂ := L*|uIn|^(b0c n^2+2)
  have hc₂ : 0 < c₂ := mul_pos hL (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _)
  obtain ⟨cap,hcap,c₀,hc₀,assemble⟩ :=
    bnasmC0_negative_cone_of_regional_rows hn hΛ hu₁.le hu.2 hl hc₂
  refine ⟨c₀,hc₀,?_⟩
  intro V0 hV0
  obtain ⟨e,he,getData⟩ := rows uIn
    ⟨(neg_le_neg (min_le_left U₁ _)).trans_lt hu.1,hu.2⟩ V0 hV0
  have hE : 0 < eps1 uIn := by
    unfold eps1
    have hAbs : |uIn| < 1 := by rw [abs_of_neg hu.2]; linarith
    exact one_div_pos.mpr (Real.logb_pos (by norm_num)
      ((lt_div_iff₀ (abs_pos.mpr hu.2.ne)).mpr (by simpa using hAbs)))
  refine ⟨min e (min cap (min (1/16) (eps1 uIn))),
    lt_min he (lt_min hcap (lt_min (by norm_num) hE)),?_⟩
  intro κ Ωb rb φb hBG hExt hCentre hCurve eps heps c T v
  have he' : eps ∈ Ioo 0 e := ⟨heps.1,heps.2.trans_le (min_le_left _ _)⟩
  have he'' : eps ∈ Ioo 0 cap :=
    ⟨heps.1,heps.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have heTail := heps.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have he16 := heTail.le.trans (min_le_left _ _)
  have ht : uIn < T :=
    ((bn01_between_iff hu.2 hu₁ heps.1).mpr (heTail.trans_le (min_le_right _ _))).1
  have ht0 := uEps_neg heps.1
  have hce : cEps c eps ≠ 0 := mul_ne_zero
    (sub_ne_zero.mpr (lt_of_le_of_lt he16 (by norm_num)).ne') (b0Par_c_pos n hn).ne'
  obtain ⟨hlo,hhi⟩ := curveBounds c eps (b0c_sq_eq n hn) heps.1.le he16
  let a := vCurveEps c Λ eps uIn
  let k := curveCoeffEps c Λ eps
  have hk : 0 < k := hKlo.trans_le hlo
  have hAbs : |uIn| ≤ 1 := by rw [abs_of_neg hu.2]; linarith
  have hPower : |uIn|^((cEps c eps)^2+1) ≤ |uIn| := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hu.2.ne)
      hAbs (show (1 : ℝ) ≤ (cEps c eps)^2+1 from le_add_of_nonneg_left (sq_nonneg _))
  have hSmall : k * |uIn|^((cEps c eps)^2+1) < 1 := calc
    _ ≤ Khi * |uIn| := mul_le_mul hhi hPower (by positivity) hKhi.le
    _ < 1 := by
      have h := mul_lt_mul_of_pos_left huK hKhi
      rwa [mul_inv_cancel₀ hKhi.ne'] at h
  have ha : uIn < a := (r63b3_mixedData_le_regionIEps le_rfl hu.2 hΛ hce hSmall).1
  have htv : T < v := (r63b3_mixedData_le_regionIEps ht.le ht0 hΛ hce hSmall).1
  have hav : a < v := by
    change vCurveEps c Λ eps uIn < vCurveEps c Λ eps T
    rw [rrP_curveFormula hce,rrP_curveFormula hce]
    apply neg_lt_neg
    refine mul_lt_mul_of_pos_left (Real.rpow_lt_rpow (abs_nonneg _) ?_ (by positivity)) hk
    rw [abs_of_neg hu.2,abs_of_neg ht0]
    exact neg_lt_neg ht
  obtain ⟨vStar,hStar,O,R,P,G,hO,hRP,hG,d,hMax,hCover,hLapse,hFirst,_,I,E,Ω,r,φ,
    _,_,_,_,_,_,_,_,_,hSame,hSol,hRows,_⟩ := getData κ Ωb rb φb hBG hExt hCentre hCurve eps he'
  refine ⟨vStar,hStar,O,R,P,G,hO,hRP,hG,d,hMax,hCover,hLapse,?_⟩
  exact assemble eps he'' ht ha.le hav htv.le vStar hStar d hCover hFirst Ω r φ hSol
    (fun p hp => (hSame p hp).2.1) (fun V hV => (hRows (uIn,V)
      ⟨le_rfl,ht.le,hV.1,hV.2⟩).1)

end CriticalCollapse.BnChainA
