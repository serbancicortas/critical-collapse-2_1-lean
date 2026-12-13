module

public import CriticalCollapse.Proofs.RrChainA.ClippedConeFlux
public import CriticalCollapse.Proofs.Rij276.CentreWeighted

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData Elem GammaCe Ri211 Riabc272 Ria279 RrChainA GarfExact Rij276

/-- Graph node R63B-4, K1e, Table T2-4. The first outgoing derivative
of the weighted scalar error scales exactly by 1-eps along the
prescribed cone. The derivative equality includes both endpoints. -/
theorem r63b4_weightedScalarConeScaling {a b eps L c : ℝ}
    (S : NonCollapsingSolutionData a b eps L)
    (hB : S.domain ⊆ D0) (hE : S.domainEps ⊆ D0)
    (hd : HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi)
    {v : ℝ} (hv : v ∈ Icc a b) :
    partialV S.domainEps (weightedScalar S.radiusEps S.phiEps (cEps c eps)) (a,v) =
      (1-eps)*partialV S.domain (weightedScalar S.radius S.phi c) (a,v) := by
  let f := fun q => S.phi q-phi c q
  let fe := fun q => S.phiEps q-phi (cEps c eps) q
  have hf : ContDiffOn ℝ 1 f S.domain := (S.solution.2.2.2.2.1.of_le (by norm_num)).sub
    (((garfExact_smooth c).2.of_le (by norm_num)).mono hB)
  have hfe : ContDiffOn ℝ 1 fe S.domainEps := (S.solutionEps.2.2.2.2.1.of_le (by norm_num)).sub
    (((garfExact_smooth (cEps c eps)).2.of_le (by norm_num)).mono hE)
  have hfeq : EqOn (fun t => fe (a,t)) (fun t => (1-eps)*f (a,t)) (Icc a b) := by
    intro t ht
    dsimp only [fe,f]
    rw [S.scalar_data t ht]
    unfold GarfExact.phi cEps
    ring
  have hreq : EqOn (fun t => S.radiusEps (a,t)) (fun t => S.radius (a,t)) (Icc a b) :=
    fun t ht => S.radius_data t ht
  have hfval : fe (a,v) = (1-eps)*f (a,v) := hfeq hv
  have hrval : S.radiusEps (a,v) = S.radius (a,v) := hreq hv
  have hd₁ := trace_hasDerivWithinAt S.cone (hf.differentiableOn (by norm_num) _ (S.cone v hv))
  have hd₂ := trace_hasDerivWithinAt S.coneEps (hfe.differentiableOn (by norm_num) _ (S.coneEps v hv))
  have hd₃ := trace_hasDerivWithinAt S.cone
    (S.solution.2.2.2.1.differentiableOn (by norm_num) _ (S.cone v hv))
  have hd₄ := trace_hasDerivWithinAt S.coneEps
    (S.solutionEps.2.2.2.1.differentiableOn (by norm_num) _ (S.coneEps v hv))
  have hfeV := (uniqueDiffOn_Icc S.hab v hv).eq_deriv _ hd₂
    ((hd₁.const_mul (1-eps)).congr_of_mem hfeq hv)
  have hrV := (uniqueDiffOn_Icc S.hab v hv).eq_deriv _ hd₄ (hd₃.congr_of_mem hreq hv)
  by_cases hr : S.radius (a,v) = 0
  · have hrE : S.radiusEps (a,v) = 0 := (hreq hv).trans hr
    have hdiag := (hd.1 (a,v) (S.cone v hv)).2.mp hr
    have hvE : v = a := hdiag.symm
    have hfz : f (a,v) = 0 := by
      subst v
      rw [show f (a,a) = S.phi (a,a)-phi c (a,a) from rfl,
        (hd.2 _ (S.cone a hv) rfl).2.1,
        (garfExact_centre c a (hB (S.cone a hv)).2).2.2.2.1]
      simp [phiCenterLog]
    have hfez : fe (a,v) = 0 := hfval.trans (by rw [hfz,mul_zero])
    change partialV S.domainEps (fun q => Real.sqrt (S.radiusEps q)*fe q) (a,v) =
      (1-eps)*partialV S.domain (fun q => Real.sqrt (S.radius q)*f q) (a,v)
    rw [sqrtProduct_partialV S.solutionEps.2.1 (S.solutionEps.2.2.2.1.of_le (by norm_num))
      hfe (S.coneEps v hv) (fun _ => hfez),
      sqrtProduct_partialV S.solution.2.1 (S.solution.2.2.2.1.of_le (by norm_num))
        hf (S.cone v hv) (fun _ => hfz),hrE,hr]
    simp
  · have hrE : S.radiusEps (a,v) ≠ 0 := fun hz => hr ((hreq hv).symm.trans hz)
    change partialV S.domainEps (fun q => Real.sqrt (S.radiusEps q)*fe q) (a,v) =
      (1-eps)*partialV S.domain (fun q => Real.sqrt (S.radius q)*f q) (a,v)
    rw [sqrtProduct_partialV S.solutionEps.2.1 (S.solutionEps.2.2.2.1.of_le (by norm_num))
      hfe (S.coneEps v hv) (fun hz => (hrE hz).elim),
      sqrtProduct_partialV S.solution.2.1 (S.solution.2.2.2.1.of_le (by norm_num))
        hf (S.cone v hv) (fun hz => (hr hz).elim)]
    rw [show partialV S.domainEps fe (a,v) = (1-eps)*partialV S.domain f (a,v) from hfeV,
      show partialV S.domainEps S.radiusEps (a,v) = partialV S.domain S.radius (a,v) from hrV,
      hrval,hfval]
    ring

/-- Graph node R63B-4, K1e, Table T2-4. The landed full Table T2
conversion transfers both background weights to the actual perturbed
radius and exponent at the transport point. -/
theorem r63b4_sourceWeightedScalarConeBound {n : ℕ} {L : ℝ}
    (hn : 4 ≤ n) (hL : L < 0) :
    ∃ C > 0, ∃ U > 0, ∃ e > 0,
    ∀ c eps uIn aTop : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
    0 < eps → eps ≤ e → uIn < 0 → |uIn| ≤ U →
    ∀ S : NonCollapsingSolutionData (uEps eps) aTop eps L,
      S.domain = regionK (c^2) (curveCoeffEps c L 0) uIn →
      HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
      S.domainEps ⊆ D0 →
      ∀ p ∈ regionIEps uIn (uEps eps) c L eps, uEps eps < p.2 → p.2 ≤ aTop →
        (p.2-p.1)/4 ≤ S.radiusEps p →
        let d := (cEps c eps)^2
        let δ := (1-d)*(3+2*d)/2
        |partialV S.domainEps (weightedScalar S.radiusEps S.phiEps (cEps c eps)) (uEps eps,p.2)| ≤
          C*Real.sqrt (S.radiusEps p)*(|p.1| *(|p.1|/|p.2|)^d+|p.1|^δ) := by
  obtain ⟨_,_,B,hB,UB,hUB,_,HB⟩ := rr63aU_estimates7 hn hL
  obtain ⟨UT,hUT,_,e,he,he16,HT⟩ := r63b2_actualTable hn hL
  refine ⟨(2:ℝ)^60*B,by positivity,min UB UT,lt_min hUB hUT,e,he,?_⟩
  intro c eps uIn aTop hc he0 he1 hu huCut S hdom hd hDE p hp hAbove hTop hGap d δ
  let a := uEps eps
  have hv : p.2 ∈ Icc a aTop := ⟨hAbove.le,hTop⟩
  have hparam : (c^2,curveCoeffEps c L 0) ∈ campaignParameters n L := by
    simpa only [cEps,sub_zero,one_mul] using r63b3srcClipped_epsParameters8 hn hL hc
      (by norm_num : (0:ℝ) ≤ 0) (by norm_num : (0:ℝ) ≤ 1/16)
  have hDB : S.domain ⊆ D0 := by
    rw [hdom]
    exact regionK_subset_D0 ((riaBc_campaign_compact (by omega : 2 ≤ n) hL).2 hparam).2.2
  have hs := LocRi191.gtContU_solution_two S.solution
  have hsB : IsDoubleNullSolution 2 L (regionK (c^2) (curveCoeffEps c L 0) uIn)
      S.OmegaSq S.radius S.phi := hdom ▸ hs
  have hdB : HasCenterData (regionK (c^2) (curveCoeffEps c L 0) uIn)
      (phiCenterLog c) S.OmegaSq S.radius S.phi := hdom ▸ hd
  have hpB : (a,p.2) ∈ regionK (c^2) (curveCoeffEps c L 0) uIn := hdom ▸ S.cone p.2 hv
  let i : Fin 13 := 3
  let j : Fin 13 := 4
  have hij : i ≠ j := by decide
  let Q := partialV S.domain (weightedScalar S.radius S.phi c) (a,p.2)
  let QE := partialV S.domainEps (weightedScalar S.radiusEps S.phiEps (cEps c eps)) (a,p.2)
  have hscale : QE = (1-eps)*Q := r63b4_weightedScalarConeScaling S hDB hDE hd hv
  have hcoeff : |1-eps| ≤ 1 := abs_le.mpr
    ⟨by linarith only [he1.trans he16],by linarith only [he0]⟩
  have hBg := ((HB c (curveCoeffEps c L 0) uIn hparam hu (huCut.trans (min_le_left _ _))
    S.OmegaSq S.radius S.phi hsB hdB).2.1 (a,p.2) hpB).2.2.2.2.1
  have hV : 0 < |p.2| := abs_pos.mpr (hDB (S.cone p.2 hv)).2.ne
  have hA : 0 < |a| := abs_pos.mpr (uEps_neg he0).ne
  have hRow {R u t x : ℝ} (hR : 0 ≤ R) (hu : 0 < |u|) (ht : 0 < |t|) :
      (∑ k ∈ ({i,j} : Finset (Fin 13)),
        R^(tableT2Radius k)*|u|^(tableT2U x k)*|t|^(tableT2V x k)) =
        Real.sqrt R*(|u| *(|u|/|t|)^x+|u|^((1-x)*(3+2*x)/2)) := by
    rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using hij),Finset.sum_singleton]
    norm_num [i,j,tableT2Radius,tableT2U,tableT2V]
    rw [Real.sqrt_eq_rpow,Real.div_rpow hu.le ht.le, Real.rpow_add hu,
      Real.rpow_one,Real.rpow_neg ht.le]
    ring
  have hBgBound : |Q| ≤ B*∑ k ∈ ({i,j} : Finset (Fin 13)),
      (S.radius (a,p.2))^(tableT2Radius k)*|a|^(tableT2U (c^2) k)*|p.2|^(tableT2V (c^2) k) := by
    rw [hRow (hd.1 _ (S.cone p.2 hv)).1 hA hV]
    change |partialV S.domain (weightedScalar S.radius S.phi c) (a,p.2)| ≤ _
    rw [hdom]
    exact hBg.trans_eq (by ring)
  have hTable := HT c eps uIn hc he0 he1 hu (huCut.trans (min_le_right _ _))
    S.OmegaSq S.radius S.phi hsB hdB p hp hAbove {i,j} B Q QE (1-eps) hB.le hcoeff hscale hBgBound
  have hP : 0 < |p.1| := abs_pos.mpr (hp.2.1.trans_lt (uEps_neg he0)).ne
  have h := hTable.2 (S.radiusEps p) hGap
  rw [hRow (by linarith only [hGap, hp.2.2.1]) hP hV] at h
  exact h.trans_eq (by dsimp [δ,d]; ring)

end CriticalCollapse.Prio7
