module

public import CriticalCollapse.Proofs.RrChainD.PhysicalIncomingEstimates
public import CriticalCollapse.Proofs.RrChainD.RenormalizedRadiusErrors
public import CriticalCollapse.Proofs.RrChainD.RenormalizedBondi

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set Elem NCData Rrx294 GammaCe RrChainA RrChainC DoubleNull Gt36

/-- RR-65-5 and RIIE2-CLOSE §4. The covered physical strip with its
dispersion margins and prescribed incoming data supplies the frozen
jets and both zeroth-order radius errors used in the Bondi estimates. -/
theorem rr655_coveredPhysicalStrip {n : ℕ} {c Λ C_N : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (A : ℝ) (hA : 0 < A) (hCN : 0 ≤ C_N) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧
    ∃ K > 0,
    ∀ uIn ∈ Ico (-U) 0, ∀ eps : ℝ,
      0 < eps → eps ≤ epsB → eps < eps1 uIn →
      ∀ V0 ≥ (0 : ℝ),
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
          (epsilonVSeam n c Λ eps) V0),
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      let vE := epsilonVSeam n c Λ eps
      let _v := epsilonSeam c Λ eps
      let t := uEps eps
      let G := strip2 uIn t vE
      let gEnd := fun V => E.OmegaEpsSq (t,V)/partialV E.domainEps E.radiusEps (t,V)
      let vaEnd := fun V => partialV E.domain E.radius (t,V)
      let a := (cEps c eps)^2
      let ga := stripGammaA Λ a t gEnd
      let va := stripDvRA Λ a t gEnd vaEnd
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc vE 0, V < 0 → E.radius (t,V) = D.radius (Eiib299.chartW n (t,V))) →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc vE 0, V < 0 → E.phi (t,V) = D.phi (Eiib299.chartW n (t,V))) →
      (∀ V ∈ Icc vE 0, V < 0 →
        E.OmegaSq (t,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1))*D.OmegaSq (Eiib299.chartW n (t,V))) →
      G ⊆ E.domainEps →
      (∀ u ∈ Icc uIn t,
        |partialU G E.phiEps (u,vE)| ≤ C_N*|u|^(-1 : ℝ) ∧
        |E.radiusEps (u,vE)-|u|/2| ≤ C_N*|u|^(c^2+2) ∧
        |partialU G E.radiusEps (u,vE)+1/2| ≤ C_N*|u|^2) →
      (∀ p ∈ G,
        0 < partialV E.domainEps E.radiusEps p ∧
        |Real.log ((E.OmegaEpsSq p/partialV E.domainEps E.radiusEps p)/ga p)| ≤ 1/2 ∧
        |Real.log (partialV E.domainEps E.radiusEps p/va p)| ≤ 1/2) →
    let a0 := c^2
    let m := (n : ℝ)
    let T := |uEps eps|
    let γ := fun x => E.OmegaSq (uEps eps,x)/partialV E.domain E.radius (uEps eps,x)
    let w := tildeV eps a0 T γ
    let wE := w vE
    let fi := Function.invFunOn w (Icc vE 0)
    let Dw := strip2 uIn (uEps eps) wE
    let Ωw := fun p : ℝ × ℝ => E.OmegaEpsSq (p.1,fi p.2)*
      Real.exp (-coneLogJacobian E a0 (fi p.2))
    let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
    let φw := fun p : ℝ × ℝ => E.phiEps (p.1,fi p.2)
    let Lw := fun p => Real.log (Ωw p)
      ∀ p ∈ Dw, ∀ j : ℕ, 1 ≤ j → j ≤ 3 →
        |sourceRadialJet Dw rw (bondiGamma Dw Ωw rw) j p| ≤
          K*(|p.1|^(-2-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ))) ∧
        |sourceRadialJet Dw rw (bondiGammabar Dw rw) j p| ≤
          K*(|p.1|^(-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ))) ∧
        |sourceRadialJet Dw rw (bondiGammabar Dw rw) 0 p| ≤ K ∧
        |sourceRadialJet Dw rw φw j p| ≤
          K*(|p.1|^(-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ))) ∧
        |sourceRadialJet Dw rw (partialU Dw φw) j p| ≤
          K*(|p.1|^(-1-(j : ℝ))+|p.2|^((1 : ℝ)/2)*|p.1|^(-(20 : ℝ))) ∧
        |sourceRadialJet Dw rw (partialU Dw φw) 0 p| ≤ K*|p.1|^(-(1 : ℝ)) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : c^2 = 1-1/(2*(n:ℝ)) := by
    rw [hc]
    have hn0 : (n:ℝ) ≠ 0 := by positivity
    field_simp
  obtain ⟨UG,hUG,hUG1,eG,heG,heG16,CG,hCG,_,_,_,_,HG⟩ :=
    strip2GJ_fromPhysicalIncoming hn hΛ hc A hA hCN
  obtain ⟨UZ,hUZ,_,eZ,heZ,heZ16,BZ,hBZ,B₀,hB₀,HZ⟩ :=
    strip2Z0_fromPhysicalIncoming hn hΛ hc hCN
  obtain ⟨UE,hUE,_,eE,heE,heE16,_,_,_,_,HE⟩ :=
    strip2GJ_actualStripEdgeBounds n hn Λ hΛ A hA
  let CZ := max (2*BZ*(2+B₀)) (BZ+|Λ|/2*(4*BZ^2)*(1/2+2*BZ*(2+B₀)))
  obtain ⟨UB,hUB,_,K,hK,HB⟩ := rr655_renormalizedStrip (Λ := Λ) (C_Z := CZ) hnR hCG
  let U := min UG (min UZ (min UE UB))
  let e := min eG (min (eZ/2) eE)
  refine ⟨U,lt_min hUG (lt_min hUZ (lt_min hUE hUB)),(min_le_left _ _).trans hUG1,
    e,lt_min heG (lt_min (half_pos heZ) heE),(min_le_left _ _).trans heG16,K,hK,?_⟩
  intro uIn huIn eps he heB he1 V₀ hV₀ D E S vE v t G gEnd vaEnd a ga va
    hSol hCentre hR hAdata hφ hΩ hCov hN hLogs a₀ m T γ w wE fi Dw Ωw rw φw _Lw
  have hAbs : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; exact neg_le.mp huIn.1
  have hSmall := hAbs
  simp only [U,le_min_iff] at hSmall
  obtain ⟨hUG',hUZ',hUE',hUB'⟩ := hSmall
  have cut {M : ℝ} (hM : |uIn| ≤ M) : uIn ∈ Ico (-M) 0 := by
    rw [abs_of_neg huIn.2] at hM
    exact ⟨by simpa using neg_le_neg hM,huIn.2⟩
  have h1 : -1 < uIn := by
    have hUsmall := (min_le_left UG (min UZ (min UE UB))).trans hUG1
    have hBound : -1 ≤ uIn := (neg_le_neg hUsmall).trans huIn.1
    by_contra! h
    have hEq : uIn = -1 := le_antisymm h hBound
    have heps : eps1 (-1 : ℝ) = 0 := by simp [eps1]
    rw [hEq,heps] at he1
    linarith
  have hu : uIn < t := ((bn01_between_iff huIn.2 h1 he).mpr he1).1
  have hVC := (rrP_actualVSeamUnit D E he).1
  have hE' := heB.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hZ' : eps < eZ :=
    (heB.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self heZ)
  have hApp := HG uIn (cut hUG') eps he (heB.trans (min_le_left _ _)) he1 V₀ hV₀ D E
    hSol hCentre hR hAdata hφ hΩ hCov hN hLogs
  obtain ⟨hw,hw1,_,_,hChartSol,_⟩ :=
    HE c hc uIn (cut hUE') eps ⟨he,hE'⟩ hu V₀ hV₀ D E hSol hCentre hAdata hR hφ hΩ hCov
  have hUnique := strip2_uniqueDiffOn hu hVC
  have hRestr := Model2.isDoubleNullSolution_mono E.solutionEps hCov hUnique
  let E₀ : NonCollapsingExteriorData D v vE 0 :=
    { E with
      hVCV0 := hVC
      cone := fun x hx => E.cone x (Icc_subset_Icc le_rfl hV₀ hx)
      coneEps := fun x hx => E.coneEps x (Icc_subset_Icc le_rfl hV₀ hx)
      radius_data := fun x hx => E.radius_data x (Icc_subset_Icc le_rfl hV₀ hx)
      scalar_data := fun x hx => E.scalar_data x (Icc_subset_Icc le_rfl hV₀ hx)
      dRadius_pos := fun x hx => E.dRadius_pos x (Icc_subset_Icc le_rfl hV₀ hx) }
  have hBulk := HZ uIn (cut hUZ') eps he hZ' he1 hu.le D E₀ hSol hCentre hR hΩ
    uIn ⟨le_rfl,hu⟩ E.OmegaEpsSq E.radiusEps E.phiEps hRestr (fun u hm => (hN u hm).2)
    (fun p hp => by
      have hV := Model2.partialV_subset hCov hUnique hp
        (E.solutionEps.2.2.2.1.differentiableOn (by norm_num) p (hCov hp))
      change 0 < partialV G E.radiusEps p ∧
        |Real.log (E.OmegaEpsSq p/partialV G E.radiusEps p/ga p)| ≤ 1/2 ∧
        |Real.log (partialV G E.radiusEps p/va p)| ≤ 1/2
      rw [hV]
      exact hLogs p hp)
  have hZero := strip2G_renormalizedRadiusErrors (a := c^2) (C := CZ) E hu hVC hV₀ hCov
    (fun p hp => by
      have hU := Model2.partialU_subset hCov hUnique hp
        (E.solutionEps.2.2.2.1.differentiableOn (by norm_num) p (hCov hp))
      obtain ⟨_,_,_,_,_,_,hErr,hUerr⟩ := hBulk p hp
      rw [hU] at hUerr
      exact ⟨hErr.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
        hUerr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩)
  have hStrip : Dw = RiiEps.strip uIn t wE := by
    ext p
    simp only [Dw,t,strip2,RiiEps.strip,mem_ofPred_eq,mem_prod,mem_Icc,and_assoc]
  have hBounds :
      ∀ p ∈ Dw,
        CG⁻¹*(|p.1|^(a₀+2)+|p.2|^(2*m-1)) ≤ partialV (Dw) rw p ∧
        partialV (Dw) rw p ≤ CG*(|p.1|^(a₀+2)+|p.2|^(2*m-1)) ∧
        CG⁻¹*(|p.1|^a₀/(|p.1|^(a₀+2)+|p.2|^(2*m-1))) ≤ (Ωw p / (partialV (Dw) rw p)) ∧
        (Ωw p / (partialV (Dw) rw p)) ≤ CG*(|p.1|^a₀/(|p.1|^(a₀+2)+|p.2|^(2*m-1))) ∧
        CG⁻¹*|p.1|^a₀ ≤ Ωw p ∧ Ωw p ≤ CG*|p.1|^a₀ ∧
        |partialV (Dw) φw p| ≤ CG*(|p.1|^(a₀+1)+|p.2|^(m-1)*|p.1|^(-(1 : ℝ)/2)) ∧
        |partialV (Dw) _Lw p| ≤ CG*(|p.1|^(a₀+1)+|p.2|^(m-1-m/(a₀+2))) ∧
        |partialV (Dw) (partialV (Dw) rw) p| ≤ CG*(|p.1|^(2*a₀+3)+|p.1|^(a₀+2)*|p.2|^(m-1-m/(a₀+2))+|p.2|^(2*m-2)) ∧
        |partialV (Dw) (partialV (Dw) φw) p| ≤ CG*(|p.1|^(2*a₀+2)+|p.2|^(m-2)*|p.1|^(-(1 : ℝ)/2)) ∧
        |partialV (Dw) (partialV (Dw) _Lw) p| ≤ CG*(|p.1|^(2*a₀+2)+|p.2|^(m-2-m/(a₀+2))) ∧
        |partialV (Dw) (partialV (Dw) (partialV (Dw) rw)) p| ≤ CG*(|p.1|^(3*a₀+4)+|p.1|^(a₀+2)*|p.2|^(m-2-m/(a₀+2))+|p.2|^(2*m-3)) ∧
        |partialV (Dw) (partialV (Dw) (partialV (Dw) φw)) p| ≤ CG*(|p.1|^(3*a₀+3)+|p.2|^(m-3)*|p.1|^(-(1 : ℝ)/2)+|p.2|^(m-2-m/(a₀+2))*|p.1|^(a₀+1)) ∧
        |partialU (Dw) φw p| ≤ CG*|p.1|^(-1 : ℝ) := hApp.1.2.2.2
  change IsDoubleNullSolution 3 Λ Dw Ωw rw φw at hChartSol
  change (∀ p ∈ Dw, |rw p-|p.1|/2| ≤ CZ*|p.1|^(a₀+2) ∧
    |partialU Dw rw p+1/2| ≤ CZ*|p.1|^(a₀+1)) at hZero
  rw [hStrip] at hChartSol hBounds hZero ⊢
  have hLower : -1 ≤ wE := by
    change wE < 0 at hw
    change |wE| ≤ 1 at hw1
    rw [abs_of_neg hw] at hw1
    exact neg_le.mp hw1
  have hout := HB uIn t wE (cut hUB').1 hu (uEps_neg he) hLower hw Ωw rw φw hChartSol
  have hA₀ : a₀ = 1-1/(2*(n:ℝ)) := ha
  exact hout (by simpa only [hA₀] using hBounds) (by simpa only [hA₀] using hZero)

end CriticalCollapse.RrChainD
