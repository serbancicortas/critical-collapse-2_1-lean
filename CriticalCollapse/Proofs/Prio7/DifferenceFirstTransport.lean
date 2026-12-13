module

public import CriticalCollapse.Proofs.Prio7.ClippedFirstScalarTransport
public import CriticalCollapse.Proofs.RrChainB.SourceEnergyGeometry
public import CriticalCollapse.Proofs.RrChainB.DeltaTriangle

@[expose] public section
namespace CriticalCollapse.Prio7
open Set DoubleNull NCData RiEps Elem GammaCe RrChainB Rij276

/-- Graph node RR-63-DB, D1u and D1v transport
(RR-63D-64C1 §1.4). The weighted first scalar difference has zero
outgoing data at the actual clipped endpoint on either branch. The
radius monotonicity and endpoint identification are derived from the
source domain, solution and prescribed cone data. -/
theorem rr63Db_clippedFirstDifferenceJet {c L eps uIn d δ A B E : ℝ}
    (hce : cEps c eps ≠ 0) (heps : 0 < eps)
    (hd : d ∈ Ico (0:ℝ) 1) (hδ : 0 ≤ δ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (S : NonCollapsingSolutionData (uEps eps) (vCurveEps c L eps (uEps eps)) eps L)
    (hdomE : S.domainEps = regionIEps uIn (uEps eps) c L eps)
    (hsub : S.domainEps ⊆ S.domain)
    (hDE : S.domainEps ⊆ closure (interior S.domainEps))
    {g : ℝ → ℝ} (hcE : HasCenterData S.domainEps g S.OmegaEpsSq S.radiusEps S.phiEps) :
    let G := S.domainEps
    let r := S.radiusEps
    let f := scalarDifference S.phi S.phiEps eps
    let w := fun q => Real.sqrt (r q)*f q
    (∀ q ∈ G, q.2 < 0 ∧ -partialU G r q ∈ Icc (1/4) (3/4) ∧
      partialV G r q ∈ Icc (1/4) (3/4) ∧ (q.2-q.1)/4 ≤ r q) →
    (∀ q ∈ G, |f q| ≤ 2*E*r q*|q.1|^δ) →
    (∀ q ∈ G, q.1 < q.2 →
      |partialU G (partialV G w) q| ≤ A*Real.sqrt (r q)*(|q.1|/|q.2|)^d+B*|q.1|^δ/Real.sqrt (r q)) →
    ∀ p ∈ G, p.1 < p.2 →
      |partialU G f p| ≤ A/(1-d)*|p.1|+(8*B+E)*|p.1|^δ ∧
      |partialV G f p| ≤ A*(|p.1|/|p.2|)^d*|p.1|+(8*B+E)*|p.1|^δ := by
  intro G r f w hRad hVal hWave p hp hlt
  let a := uEps eps
  let b := min p.2 a
  have hpR : p ∈ regionIEps uIn a c L eps := hdomE ▸ hp
  have hV : b ≤ p.2 := min_le_left _ _
  have hU : p.1 ≤ b := le_min hlt.le hpR.2.1
  have htri := rr63Dc2I2_triangleInRegion hce (uEps_neg heps) hpR
  have hSegU (s : ℝ) (hs' : s ∈ Icc p.1 b) : (s,p.2) ∈ G := by
    change (s,p.2) ∈ S.domainEps
    rw [hdomE]
    exact htri ⟨hs'.1,hs'.2.trans (min_le_right _ _),hs'.2.trans hV,le_rfl⟩
  have hSegV (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ G := by
    change (p.1,t) ∈ S.domainEps
    rw [hdomE]
    exact ⟨hpR.1,hpR.2.1,ht.1,ht.2.trans hpR.2.2.2⟩
  have hF : ContDiffOn ℝ 2 f G :=
    (S.solutionEps.2.2.2.2.1.of_le (by norm_num)).sub
      (contDiffOn_const.mul ((S.solution.2.2.2.2.1.of_le (by norm_num)).mono hsub))
  have hR2 : ContDiffOn ℝ 2 r G := S.solutionEps.2.2.2.1.of_le (by norm_num)
  have hAnti : AntitoneOn (fun s => r (s,p.2)) (Icc p.1 b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (hR2.continuousOn.comp (by fun_prop) hSegU)
    · rw [interior_Icc]
      intro s hs'
      have hc' := hSegU s ⟨hs'.1.le,hs'.2.le⟩
      have hl : HasDerivWithinAt (fun x : ℝ => (x,p.2)) ((1:ℝ),0) (Icc p.1 b) s :=
        (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ p.2)
      have hv := ((hR2.differentiableOn (by norm_num) _ hc').hasFDerivWithinAt
        |>.comp_hasDerivWithinAt s hl hSegU).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
      exact hv.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs'
      have hq := hSegU s ⟨hs'.1.le,hs'.2.le⟩
      have hl : HasDerivWithinAt (fun x : ℝ => (x,p.2)) ((1:ℝ),0) (Icc p.1 b) s :=
        (hasDerivWithinAt_id s _).prodMk (hasDerivWithinAt_const s _ p.2)
      have hv := ((hR2.differentiableOn (by norm_num) _ hq).hasFDerivWithinAt
        |>.comp_hasDerivWithinAt s hl hSegU).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)
      rw [hv.deriv]
      change partialU G r (s,p.2) ≤ 0
      have hh := (hRad _ hq).2.1
      linarith only [hh.1]
  have hMono : MonotoneOn (fun t => r (p.1,t)) (Icc p.1 p.2) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (hR2.continuousOn.comp (by fun_prop) hSegV)
    · rw [interior_Icc]
      intro t ht
      exact ((trace_hasDerivWithinAt hSegV
        (hR2.differentiableOn (by norm_num) _ (hSegV t ⟨ht.1.le,ht.2.le⟩))).hasDerivAt
          (Icc_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      have hq := hSegV t ⟨ht.1.le,ht.2.le⟩
      change 0 ≤ deriv (fun x => r (p.1,x)) t
      rw [((trace_hasDerivWithinAt hSegV (hR2.differentiableOn (by norm_num) _ hq)).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)).deriv]
      exact (by norm_num : (0:ℝ) ≤ 1/4).trans (hRad _ hq).2.2.1.1
  have hRU (q : ℝ × ℝ) (hq : q ∈ G) : |partialU G r q| ≤ 3/4 := by
    have hu := (hRad q hq).2.1
    exact abs_le.mpr ⟨by linarith only [hu.2],by linarith only [hu.1]⟩
  have hRV (q : ℝ × ℝ) (hq : q ∈ G) : |partialV G r q| ≤ 3/4 := by
    have hv := (hRad q hq).2.2.1
    rw [abs_of_nonneg ((by norm_num : (0:ℝ) ≤ 1/4).trans hv.1)]
    exact hv.2
  have hfZero (q : ℝ × ℝ) (hq : q ∈ G) (hz : r q = 0) : f q = 0 :=
    abs_eq_zero.mp (le_antisymm (by simpa [hz] using hVal q hq) (abs_nonneg _))
  have hbG := hSegU b ⟨hU,le_rfl⟩
  have hbZero : partialV G w (b,p.2) = 0 := by
    change partialV G (fun q => Real.sqrt (r q)*f q) (b,p.2) = 0
    rw [sqrtProduct_partialV S.solutionEps.2.1 (hR2.of_le (by norm_num))
      (hF.of_le (by norm_num)) hbG (hfZero _ hbG)]
    rcases le_or_gt p.2 a with hle | hgt
    · have h := (hcE.1 _ hbG).2.mpr (min_eq_left hle)
      have hz : r (b,p.2) = 0 := h
      rw [hz,Real.sqrt_zero]
      simp
    · have heq : b = a := min_eq_right hgt.le
      have hBg : (b,p.2) ∈ regionIEps uIn a c L eps := by
        change (b,p.2) ∈ S.domainEps at hbG
        exact hdomE ▸ hbG
      rw [heq] at hBg ⊢
      have hvb : p.2 ∈ Icc a (vCurveEps c L eps a) := ⟨hgt.le,hBg.2.2.2⟩
      obtain ⟨hf0,hf1⟩ := rr63C_zeroCone S hsub p.2 hvb
      change f (a,p.2) = 0 at hf0
      change partialV G f (a,p.2) = 0 at hf1
      rw [show partialV S.domainEps f (a,p.2) = 0 from hf1,hf0]
      simp
  have h0 := (hcE.1 _ (hSegV p.1 ⟨le_rfl,hlt.le⟩)).2.mpr rfl
  have H := r63b4_clippedFirstScalarTransport S.solutionEps.2.1 hR2 hF hlt
    (hRad p hp).1 hU hV hd hδ hA hB hE hSegU hSegV
    (fun t ht => hDE (hSegV t ⟨ht.1.le,ht.2.le⟩))
    (fun q hq => (hRad q hq).2.2.2) (fun q hq => (hcE.1 q hq).1)
    (fun t ht => hAnti ⟨le_rfl,hU⟩ ht ht.1)
    (fun t ht => hMono ht ⟨hlt.le,le_rfl⟩ ht.2) hRU hRV hVal h0
    (J := 0) hWave (by rw [hbZero,abs_zero,mul_zero])
  simpa only [add_zero,Prod.mk.eta] using H

end CriticalCollapse.Prio7
