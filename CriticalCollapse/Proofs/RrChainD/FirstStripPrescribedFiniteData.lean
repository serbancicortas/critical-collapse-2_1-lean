module

public import CriticalCollapse.Proofs.RrChainD.FirstStripFiniteTraceTransfer
public import CriticalCollapse.Proofs.RrChainB.CurveBasicData
public import CriticalCollapse.Proofs.RrChainB.I2MixedCentre
public import CriticalCollapse.Proofs.RrChainA.ClippedFullSource
public import CriticalCollapse.Proofs.Eps290.Approximate

@[expose] public section

namespace CriticalCollapse.RrChainD

open Set Geom NCData Elem LocRi191 Gcc258 RrChainA RrChainB B0 MiscBGB Ri211 DoubleNull

/-- Graph node RR-64-B1 (matching data, RR64B-CLOSE §3.1).
The prescribed finite Region I trace supplies the eight matching
rows on the same mixed development, with the radius lower bound
on all of its covered Region I part. The coefficient in this data
construction comes from the verified RR-64-A curve estimates. -/
theorem rr64b1_prescribedFiniteData {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0, ∃ E > 0,
    ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    ∀ uIn ∈ Ico (-U) 0, ∀ eps ∈ Ioo (0:ℝ) (min E (eps1 uIn)),
      let t := uEps eps
      let vCap := vCurveEps c Λ eps t
      let d := cEps c eps
      let I := regionIEps uIn t c Λ eps
      let a := phiCenterLog d
      uIn < t → t < vCap →
      ∀ X η : ℝ, ∀ (XL : ℝ → ℝ × ℝ × ℝ) (Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ),
      MixedData 3 Λ uIn t X η a XL Ω₀ r₀ φ₀ →
      ∀ M : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X)
        centerLine a (fun p => Real.exp (mixedDatum t a XL p).2.1)
        (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
      IsMaximalBackwardDevelopment M → I ⊆ M.domain →
      (∀ v ∈ Icc t vCap, M.radius (t,v) = bgSourceRadius hn hΛ uIn (t,v) ∧
        M.scalar (t,v) = (1-eps)*((c/b0c n)*bgSourceScalar hn hΛ uIn (t,v))) →
      (∀ p ∈ I, (p.2-p.1)/4 ≤ M.radius p ∧ 1/4 ≤ partialV M.domain M.radius p) ∧
      ∀ u ∈ Icc uIn t,
        let p := (u,vCurve d Λ u)
        let α := alphaC d
        let ν := partialV M.domain M.radius p
        let θ := Real.sqrt (M.radius p)*partialV M.domain M.scalar p/ν
        p ∈ I ∧
        |M.scalar p-(-d*Real.log (-u)-2*d*Real.log (1/2*(1+Real.sqrt (p.2/u))))| ≤
          C*|u|^(2-α+α/(2*d^2)) ∧
        |partialU M.domain M.scalar p-(-d/u)*(1-Real.sqrt (p.2/u))| ≤
          C*|u|^(1-α+α/(2*d^2)) ∧
        |partialV M.domain M.scalar p-d/(|p.2|+Real.sqrt (u*p.2))| ≤ C*|u|^(1-α) ∧
        abs (θ^2*ν-d^2/|p.2|) ≤ C*(|u|^(2-α)*|p.2|^(-1:ℝ)) ∧
        |M.radius p-(p.2-u)/2| ≤ C*|u|^3 ∧
        |partialU M.domain M.radius p+1/2| ≤ C*|u|^2 ∧
        |ν-1/2| ≤ C*|u|^(2-α) ∧
        |Real.log (M.lapse p/ν)-(Real.log 2-2*d^2*Real.log (4*Real.sqrt (p.2/u)))| ≤
          C*|u|^(2-α) := by
  let z := (2*(n:ℝ)-1)/(2*(n:ℝ))
  let uA := ((2:ℝ)^(33/20:ℝ)*curveCoeffEps (Real.sqrt z) Λ 0)^(-4/7:ℝ)
  have huA : 0 < uA := Real.rpow_pos_of_pos
    (mul_pos (by positivity) (rrP_curveCoefficient_pos hΛ)) _
  obtain ⟨C,hC,UC,hUC,EC,hEC,HC⟩ := rr64A_sourceCurveBasicData hn hΛ
  obtain ⟨_,_,UR,hUR,ER,hER,hERsmall,HR⟩ := r63b3_source hn hΛ
  refine ⟨C,hC,min (min UC uA) UR,lt_min (lt_min hUC huA) hUR,min EC ER,lt_min hEC hER,?_⟩
  intro c hc uIn hu eps he t vCap d I a hIn hTop X η XL Ω₀ r₀ φ₀ hMixed M hMax hCover hTrace
  have ht := uEps_neg he.1
  have hAbs : |uIn| ≤ UR := by
    rw [abs_of_neg hu.2]
    exact (neg_le.mp hu.1).trans (min_le_right _ _)
  have heC : eps ∈ Ioo (0:ℝ) (min EC (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      (he.2.trans_le (min_le_right _ _))⟩
  have heR := he.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  obtain ⟨Ω,r,φ,hSol,hCentre,hCone,hRows⟩ := HC c hc uIn
    ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩ eps heC
  obtain ⟨ΩR,rR,φR,hSolR,hCentreR,hConeR,hRowsR⟩ := HR c hc uIn hu.2 hAbs eps he.1 heR hIn
  have hConeI (v : ℝ) (hv : v ∈ Icc t vCap) : (t,v) ∈ I :=
    ⟨hIn.le,le_rfl,hv.1,hv.2⟩
  have hSlopeR (v : ℝ) (hv : v ∈ Icc t vCap) : 0 < partialV I rR (t,v) :=
    (by norm_num : (0:ℝ) < 1/4).trans_le (hRowsR _ (hConeI v hv)).2.2.2.1
  have hEq := r63b4_prescribedRegionI_eq hΛ ht hIn.le hTop hSol hSolR hCentre hCentreR
    (fun v hv => (hCone v (hConeI v hv)).1.trans (hConeR v (hConeI v hv)).1.symm)
    (fun v hv => (hCone v (hConeI v hv)).2.trans (hConeR v (hConeI v hv)).2.symm) hSlopeR
  have hEqR : EqOn r rR I := fun p hp => (hEq p hp).2.1
  have hSlope (v : ℝ) (hv : v ∈ Icc t vCap) : 0 < partialV I r (t,v) :=
    (partialV_congr hEqR (hConeI v hv)).symm ▸ hSlopeR v hv
  have hMcentre := rr63Dc2I2_mixedFullCentre hΛ ht hMixed M hMax
  have hTransfer := rr64b1_finiteTraceTransfer hΛ ht hIn.le hTop M hCover hMcentre hSol hCentre
    (fun v hv => ⟨(hTrace v hv).1.trans (hCone v (hConeI v hv)).1.symm,
      (hTrace v hv).2.trans (hCone v (hConeI v hv)).2.symm⟩) hSlope
  have hRlow (p : ℝ × ℝ) (hp : p ∈ I) :
      (p.2-p.1)/4 ≤ M.radius p ∧ 1/4 ≤ partialV M.domain M.radius p := by
    obtain ⟨_,hr,_,_,hν,_,_⟩ := hTransfer p hp
    rw [hr,hEqR hp,hν,partialV_congr hEqR hp]
    exact ⟨(hRowsR p hp).2.2.2.2.2.1,(hRowsR p hp).2.2.2.1⟩
  refine ⟨hRlow,?_⟩
  intro u hu' p α ν θ
  have hu0 := hu'.2.trans_lt ht
  have hpEq : (u,vCurveEps c Λ eps u) = p :=
    Prod.ext rfl (congrFun (Eps290.vCurveEps_eq_vCurve c Λ eps) u)
  have hvEq : vCurveEps c Λ eps u = p.2 := congrArg Prod.snd hpEq
  have hR := hRows u hu'
  simp only [hvEq] at hR
  obtain ⟨hp,hf,hfu,_,hfv,hflux,hr,hru,hrv,_,_,hlog,_,_⟩ := hR
  obtain ⟨hO,hR,hF,hRU,hRV,hFU,hFV⟩ := hTransfer p hp
  have hc0 : 0 < c^2 := (by norm_num : (0:ℝ) < 7/8).trans_le (rrP_sourceParameterBounds hn hc).1
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hER₁ : ER ≤ 1 := hERsmall.trans ((div_le_one (by positivity)).mpr
    (by nlinarith only [hn',sq_nonneg ((n:ℝ)-4)]))
  have he1 : eps < 1 := heR.trans_le hER₁
  have hd : d ≠ 0 := mul_ne_zero (sub_pos.mpr he1).ne' (sq_pos_iff.mp hc0)
  have hv0 := vCurveEps_neg c Λ eps u hΛ hd hu0
  have hp0 : p.2 < 0 := hpEq ▸ hv0
  have hrp : 0 < partialV I r p := by
    rw [partialV_congr hEqR hp]
    exact (by norm_num : (0:ℝ) < 1/4).trans_le (hRowsR p hp).2.2.2.1
  have hα : α/(2*d^2) = (d^2+1)/2 := by
    dsimp only [α,alphaC]
    field_simp [hd]
  change partialV M.domain M.radius p = partialV I r p at hRV
  change partialV M.domain M.scalar p = partialV I φ p at hFV
  have hSqrt : Real.sqrt (|p.2|/|u|) = Real.sqrt (p.2/u) := by
    rw [abs_of_neg hp0,abs_of_neg hu0,neg_div_neg_eq]
  have hLogArg : (1+Real.sqrt (p.2/u))/2 = 1/2*(1+Real.sqrt (p.2/u)) := by ring
  refine ⟨hp,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hF,hα]
    rw [hSqrt,hLogArg] at hf
    simp only [abs_of_neg hu0] at hf ⊢
    exact hf
  · rw [hFU,hα]
    rw [hSqrt,show d/|u| = -d/u by rw [abs_of_neg hu0,div_neg,neg_div]] at hfu
    exact hfu
  · rw [hFV]
    simp only [abs_of_neg hu0,abs_of_neg hp0,neg_mul_neg] at hfv ⊢
    exact hfv
  · have hθ : θ^2*ν = r p*(partialV I φ p)^2/partialV I r p := by
      dsimp only [θ,ν]
      rw [hR,hFV,hRV,div_pow,mul_pow,Real.sq_sqrt (hCentre.1 p hp).1]
      field_simp [hrp.ne']
    rw [hθ]
    simp only [div_eq_mul_inv,Real.rpow_neg (abs_nonneg p.2),Real.rpow_one,mul_assoc] at hflux ⊢
    exact hflux
  · rw [hR]
    simpa only [abs_of_neg hu0,abs_of_neg hp0,neg_sub_neg,Real.rpow_natCast] using hr
  · exact hRU.symm ▸ hru
  · dsimp only [ν]
    rw [hRV]
    exact hrv
  · dsimp only [ν]
    rw [hO,hRV]
    rw [hSqrt] at hlog
    exact hlog

end CriticalCollapse.RrChainD
