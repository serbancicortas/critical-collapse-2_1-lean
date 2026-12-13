module

public import CriticalCollapse.Proofs.MiscBGB.LandedComparability
public import CriticalCollapse.Proofs.MiscBGB.S2SlopeContract
public import CriticalCollapse.Proofs.MiscBGB.SecondStripBackgroundFull

public import CriticalCollapse.Proofs.MiscBGB.SecondStripSeamWidth

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Gt36 Elem GammaCe Rrx294 RrChainC B0 NCData

/-- Graph node S2-K20 (BDFAM-CLOSE §§2.2 and 2.6).
The actual fixed-Lambda seam and landed chart comparability supply the
source widths. The complete S2-C0 and RR-65-4 conclusions remain
the two named predecessors. -/
theorem s2K20_of_source_width {n : ℕ} (hn : 4 ≤ n)
    {Lambda : ℝ} (hLambda : Lambda < 0) :
    ∃ UB > 0, ∃ At ≥ (1:ℝ), ∀ (J : Type*) (c : ℝ) (eps uIn V0 : J → ℝ)
      (Dsrc : (j : J) → NonCollapsingInteriorData (uEps (eps j)) (eps j) Lambda)
      (Esrc : (j : J) → NonCollapsingExteriorData (Dsrc j)
        (epsilonSeam c Lambda (eps j)) (epsilonVSeam n c Lambda (eps j)) (V0 j)),
      c^2 = 1-1/(2*(n:ℝ)) →
      (∀ j, 0 < eps j ∧ eps j ≤ 1/16) → (∀ j, uIn j ∈ Ico (-UB) 0) →
      (∀ j, 0 ≤ V0 j) →
      (∀ j, IsDoubleNullSolution 2 Lambda
        {p : ℝ × ℝ | uIn j ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
        (Dsrc j).OmegaSq (Dsrc j).radius (Dsrc j).phi) →
      (∀ j, HasCenterData {p : ℝ × ℝ | uIn j ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
        (phiCenterLog c) (Dsrc j).OmegaSq (Dsrc j).radius (Dsrc j).phi) →
      (∀ j V, V ∈ Icc (epsilonVSeam n c Lambda (eps j)) 0 → V < 0 →
        (Esrc j).radius (uEps (eps j),V) =
          (Dsrc j).radius (Eiib299.chartW n (uEps (eps j),V))) →
      (∀ j V, V ∈ Icc (epsilonVSeam n c Lambda (eps j)) 0 → V < 0 →
        (Esrc j).OmegaSq (uEps (eps j),V) =
          (2*(n:ℝ)*|V|^(2*(n:ℝ)-1))*(Dsrc j).OmegaSq (Eiib299.chartW n (uEps (eps j),V))) →
      ∀ (De : J → Set (ℝ × ℝ)) (Omega2e re phie : J → ℝ × ℝ → ℝ) (A : ℝ),
    let V : J → ℝ := fun j => epsilonVSeam n c Lambda (eps j)
    let gammaTrace : J → ℝ → ℝ := fun j x =>
      (Esrc j).OmegaSq (uEps (eps j),x)/partialV (Esrc j).domain (Esrc j).radius (uEps (eps j),x)
    let chi : J → ℝ → ℝ := fun j => stripOutgoingCoordinate (Elem.uEps (eps j)) c (eps j) (gammaTrace j)
    let Ve : J → ℝ := fun j => chi j (V j)
    let inverseChart : J → ℝ → ℝ := fun j => Function.invFunOn (chi j) (Icc (V j) 0)
    ∀ (hA : 1 ≤ A)
      (hu : ∀ j, uIn j ≤ Elem.uEps (eps j) ∧ Elem.uEps (eps j) < 0)
      (hsol : ∀ j, IsDoubleNullSolution 3 Lambda (De j) (Omega2e j) (re j) (phie j))
      (hi : ∀ j, De j ⊆ closure (interior (De j)))
      (hDomain : ∀ j, Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0 ⊆ De j)
      (hS2C0 : ∃ uR Cr Cru Cg Cn epsR : ℝ,
        0 < uR ∧ 0 < Cr ∧ 0 < Cru ∧ 0 < Cg ∧ 0 < Cn ∧ 0 < epsR ∧ ∀ j,
        |uIn j| ≤ uR → eps j ≤ epsR →
        ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
          Cr⁻¹ * |p.1| ≤ re j p ∧ re j p ≤ Cr * |p.1| ∧
          |partialU (De j) (re j) p| ≤ Cru ∧
          |bondiGammabar (De j) (re j) p| ≤ Cg ∧
          |partialU (De j) (phie j) p| ≤ Cn * |p.1| ^ (-1 : ℝ))
      (hRR654 : ∀ j, ContDiffOn ℝ 3 (phie j) (Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0) ∧
      ContDiffOn ℝ 3 (fun q => Real.log ((Omega2e j) q)) (Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0) ∧
      ContDiffOn ℝ 4 (re j) (Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0) ∧ ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
      A⁻¹ * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (De j) (re j) p ∧
      partialV (De j) (re j) p ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
      A⁻¹ * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ bondiGamma (De j) (Omega2e j) (re j) p ∧
      bondiGamma (De j) (Omega2e j) (re j) p ≤ A * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
      A⁻¹ * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ≤ (Omega2e j) p ∧
      (Omega2e j) p ≤ A * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ∧
      |partialV (De j) (phie j) p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV (De j) (fun q => Real.log ((Omega2e j) q)) p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV (De j) (partialV (De j) (re j)) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 3) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)) ∧
      |partialV (De j) (partialV (De j) (phie j)) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |(inverseChart j) p.2| ^ (n - 2) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV (De j) (partialV (De j) (fun q => Real.log ((Omega2e j) q))) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV (De j) (partialV (De j) (partialV (De j) (re j))) p| ≤ A * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 4) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |(inverseChart j) p.2| ^ (2 * (n : ℝ) - 3)) ∧
      |partialV (De j) (partialV (De j) (partialV (De j) (phie j))) p| ≤ A * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 3) + |(inverseChart j) p.2| ^ (n - 3) * |p.1| ^ (-1 / 2 : ℝ) + |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) * |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1))) ,
      ∃ U C E : ℝ, 0 < U ∧ 0 < C ∧ 0 < E ∧ ∀ j,
        |uIn j| ≤ U → 0 < eps j → eps j ≤ E →
        let Db := B0.toUV n '' B0.b0D (uIn j)
        let DbClosed := {p : ℝ × ℝ | uIn j ≤ p.1 ∧ p.1 < 0 ∧
          B0.b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
        ∃ Ob rb φb : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 3 Lambda DbClosed Ob rb φb ∧
          EqOn Ob (bgCommonLapse hn hLambda (uIn j)) Db ∧
          EqOn rb (bgCommonRadius hn hLambda (uIn j)) Db ∧
          EqOn φb (bgCommonScalar hn hLambda (uIn j)) Db ∧
          ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
            let pb : ℝ × ℝ := (p.1,inverseChart j p.2)
            (∀ q : KFamily,
              |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) p| +
                |partialV DbClosed (q.value DbClosed Ob rb φb) pb| ≤ C * |p.1| ^ (-12 : ℝ) ∧
              |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) p| +
                |partialV DbClosed (q.value DbClosed Ob rb φb) pb| ≤ C * |p.1| ^ (-20 : ℝ) ∧
              |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) p| +
                |partialV DbClosed (q.value DbClosed Ob rb φb) pb| ≤ C * |p.1| ^ (-100 : ℝ)) ∧
            |partialV (De j) (KFamily.value .radialNull (De j) (Omega2e j) (re j) (phie j)) p| +
              |partialV DbClosed (KFamily.value .radialNull DbClosed Ob rb φb) pb| ≤
              C * |p.1| ^ (-8 : ℝ) := by
  obtain ⟨UB,hUB,At,hAt,HComp⟩ := source_coordinate_comparability n hn Lambda hLambda
  refine ⟨UB,hUB,At,hAt,?_⟩
  intro J c eps uIn V0 Dsrc Esrc hcn heps huCut hV0 hBgSol hBgCenter hRadiusChart hLapseChart
    De Omega2e re phie A V gammaTrace chi Ve inverseChart
    hA hu hsol hi hDomain hS2C0 hRR654
  have hnR : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) := by
    rw [hcn]
    field_simp
  have hV : ∀ j, V j ≤ 0 := by
    intro j
    exact (RrChainA.rrP_actualVSeamUnit (Dsrc j) (Esrc j) (heps j).1).1.le
  have hcAt : 0 ≤ 4 * At := by positivity
  obtain ⟨KV, hKV1, Hwidth⟩ := secondStrip_source_seam_widths hn hLambda
  have hKV : 0 ≤ KV := zero_le_one.trans hKV1
  have hComp (j : J) (t : ℝ) (ht : t ∈ Icc (V j) 0) :=
    HComp c (eps j) (uIn j) (V0 j) hc (heps j).1
      (show eps j < 1 by linarith only [(heps j).2]) (huCut j)
      (hu j).1 (hV0 j) (Dsrc j) (Esrc j) (hBgSol j) (hBgCenter j)
      (hRadiusChart j) (hLapseChart j) t ht
  have hWidths (j : J) :
      |V j| ≤ KV * |uEps (eps j)| ^ (1 / (n : ℝ)) ∧
      |V j| ^ n ≤ 2 * KV ^ n * |uEps (eps j)| ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / 2) ∧
      |V j| ^ (2 * n) ≤ 4 * KV ^ (2 * n) * |uEps (eps j)| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) ∧
      |Ve j| ≤ (4 * At) * |V j| :=
    let hw := Hwidth c (eps j) hcn (heps j).1 (heps j).2
    ⟨hw.1,hw.2.1,hw.2.2,(hComp j (V j) ⟨le_rfl,hV j⟩).2.2.2.2⟩
  have hTilde : ∀ j t, t ∈ Icc (V j) 0 →
      HasDerivWithinAt (chi j)
        ((2*|uEps (eps j)|^(c^2)/gammaTrace j t)^(eps j*(2-eps j))) (Icc (V j) 0) t ∧
      At⁻¹*(4:ℝ)^(-(c^2+2)) ≤ (2*|uEps (eps j)|^(c^2)/gammaTrace j t)^(eps j*(2-eps j)) ∧
      (2*|uEps (eps j)|^(c^2)/gammaTrace j t)^(eps j*(2-eps j)) ≤ 4*At := by
    intro j t ht
    have hh := hComp j t ht
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
  have hEps := s2SlopeE_of_graph_predecessors (De := De) (Omega2e := Omega2e) (re := re)
    (phie := phie) (uIn := uIn) (V := V) (eps := eps) (gammaTrace := gammaTrace)
    (c := c) (Lambda := Lambda) (KV := KV) (kappa := 4 * At) (A := A) (At := At)
    hn hcn hA hAt hKV hcAt hu hV hsol hi hDomain hTilde hS2C0 hWidths hRR654
  obtain ⟨UE,CE,EE,hUE,hCE,hEE,HE⟩ := hEps
  obtain ⟨UP,hUP,_,_,CP,hCP,HP⟩ := bgCommon_secondStrip_slopes hn hLambda
  let U := min UE UP
  refine ⟨U,CE+CP,EE,lt_min hUE hUP,add_pos hCE hCP,hEE,?_⟩
  intro j hj he heE Db DbClosed
  have huP : uIn j ∈ Ico (-UP) 0 := by
    refine ⟨?_,(huCut j).2⟩
    rw [abs_of_neg (huCut j).2] at hj
    have hUP' : U ≤ UP := min_le_right _ _
    linarith only [hj,hUP']
  obtain ⟨Ob,rb,φb,hBsol,hOb,hrb,hφb,hB⟩ := HP (uIn j) huP
  have hK : 0 < At⁻¹*(4:ℝ)^(-(c^2+2)) := by
    have hAt0 : 0 < At := by linarith
    positivity
  have hRange := (stripOutgoingCoordinate_inverse_of_jacobian (c := c) (eps := eps j)
    (gamma := gammaTrace j) (hV j) hK
    (fun t ht => ⟨(hTilde j t ht).1, (hTilde j t ht).2.1⟩)).2.2.2
  have hSeam : epsilonSeam c Lambda (eps j) =
      vCurveEps (b0c n) Lambda (eps j) (Elem.uEps (eps j)) := by
    simp only [epsilonSeam,vCurveEps,zEps,alphaEps,cEps,mul_pow,hcn,b0Par_c_sq n hn]
  refine ⟨Ob,rb,φb,hBsol,hOb,hrb,hφb,?_⟩
  intro p hp pb
  have hW : inverseChart j p.2 ∈ Icc (V j) 0 := (hRange p.2 hp.2).1
  have hSeam0 : epsilonSeam c Lambda (eps j) < 0 := by
    have hc0 : c ≠ 0 := by
      have hmin := (strip_exponent_margins hn).1
      rw [← hcn] at hmin
      intro hz
      rw [hz,zero_pow (by decide : 2 ≠ 0)] at hmin
      norm_num at hmin
    have hce : cEps c (eps j) ≠ 0 := mul_ne_zero (by linarith only [(heps j).2]) hc0
    exact vCurveEps_neg c Lambda (eps j) _ hLambda hce (Elem.uEps_neg he)
  let v := B0.b0vOfV n (inverseChart j p.2)
  have hv0 : v ≤ 0 := neg_nonpos.mpr (Real.rpow_nonneg (abs_nonneg _) _)
  have hv : vCurveEps (b0c n) Lambda (eps j) (Elem.uEps (eps j)) ≤ v := by
    rw [← hSeam]
    have hL := (background_power_chart 3 hn).leftInvOn hSeam0
    change B0.b0vOfV n (V j) = epsilonSeam c Lambda (eps j) at hL
    rw [← hL]
    apply neg_le_neg
    apply Real.rpow_le_rpow (abs_nonneg _)
    · rw [abs_of_nonpos hW.2,abs_of_nonpos (hV j)]
      exact neg_le_neg hW.1
    · positivity
  have hBack : B0.toUV n (p.1,v) = pb := by
    change (p.1,B0.b0Vchart n v) = (p.1,inverseChart j p.2)
    apply congrArg (fun V : ℝ => (p.1,V))
    rcases hW.2.lt_or_eq with hw | hw
    · exact B0.b0Vchart_b0vOfV (by omega) hw
    · have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hne : (1/(2*(n:ℝ))) ≠ 0 := by positivity
      have hne' : 2*(n:ℝ) ≠ 0 := by positivity
      rw [show v = B0.b0vOfV n (inverseChart j p.2) from rfl,hw,B0.b0vOfV,
        abs_zero,Real.zero_rpow hne',neg_zero,B0.b0Vchart,
        abs_zero,Real.zero_rpow hne,neg_zero]
  have hb := hB (eps j) p.1 v he (heps j).2 hp.1 hv hv0
  change (∀ q : KFamily, _) ∧ _ at hb
  rw [hBack] at hb
  have hh := HE j (hj.trans (min_le_left _ _)) he heE p hp
  have pair {x y k : ℝ} (hx : x ≤ CE * |p.1|^k) (hy : y ≤ CP * |p.1|^k) :
      x+y ≤ (CE+CP)*|p.1|^k := by rw [add_mul]; exact add_le_add hx hy
  exact ⟨fun q => ⟨pair (hh.1 q).1 (hb.1 q).1,
    pair (hh.1 q).2.1 (hb.1 q).2.1,pair (hh.1 q).2.2 (hb.1 q).2.2⟩,
    pair hh.2 hb.2⟩

end CriticalCollapse.MiscBGB
