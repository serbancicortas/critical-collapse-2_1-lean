module

public import CriticalCollapse.Proofs.RrChainD.ActualBulkTransfer
public import CriticalCollapse.Proofs.RrChainD.PhysicalIncomingEstimates

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set Elem GammaCe NCData Rrx294 RrChainA RrChainC RrChainD

/-- Graph node BNCD-H5 (LAST6-CLOSE §3.2, items 1–2).
The full physical STRIP2-Z0 conclusion transfers on the same exterior
solution to the prescribed zero-normalized strip. Radius and its incoming
derivative retain their error constants at every point, including both
outgoing endpoints. The lapse and outgoing radius bounds absorb the
compact-chart Jacobian and the quotient lapse is unchanged. -/
theorem bncdH5_transport_strip2Z0_of_inputs
    {n : ℕ} {uIn t eps Λ vC VC V0 a A B Cᵣ Cᵤ : ℝ}
    {D : NonCollapsingInteriorData t eps Λ}
    (E : NonCollapsingExteriorData D vC VC V0)
    (hu : uIn < t) (hVC : VC < 0) (hV0 : 0 ≤ V0)
    (hcover : strip2 uIn t VC ⊆ E.domainEps)
    (hA : 1 ≤ A) (hB : 1 ≤ B)
    (γapprox : ℝ × ℝ → ℝ) :
    let m := 2 * (n : ℝ) - 1
    let w := tildeV eps a |t|
      (fun V => E.OmegaSq (t,V) / partialV E.domain E.radius (t,V))
    let fi := Function.invFunOn w (Icc VC 0)
    let Q := strip2 uIn t (w VC)
    let Ωw := fun p : ℝ × ℝ => E.OmegaEpsSq (p.1,fi p.2) *
      Real.exp (-coneLogJacobian E a (fi p.2))
    let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
    let φw := fun p : ℝ × ℝ => E.phiEps (p.1,fi p.2)
    let K := B * (4*A^2) * B^m
    0 ≤ m →
    (∀ V ∈ Icc VC 0,
      B⁻¹ ≤ Real.exp (-coneLogJacobian E a V) ∧
      Real.exp (-coneLogJacobian E a V) ≤ B ∧
      |V| ≤ B*|w V| ∧ |w V| ≤ B*|V|) →
    (∀ p ∈ strip2 uIn t VC,
      (|p.1|^(a+2)+|p.2|^m)/(2*A) ≤ partialV E.domainEps E.radiusEps p ∧
      partialV E.domainEps E.radiusEps p ≤ 2*A*(|p.1|^(a+2)+|p.2|^m) ∧
      γapprox p/2 ≤ E.OmegaEpsSq p/partialV E.domainEps E.radiusEps p ∧
      E.OmegaEpsSq p/partialV E.domainEps E.radiusEps p ≤ 2*γapprox p ∧
      |p.1|^a/(4*A^2) ≤ E.OmegaEpsSq p ∧ E.OmegaEpsSq p ≤ 4*A^2*|p.1|^a ∧
      |E.radiusEps p-|p.1|/2| ≤ Cᵣ*|p.1|^(a+2) ∧
      |partialU E.domainEps E.radiusEps p+1/2| ≤ Cᵤ*|p.1|^(a+1)) →
    IsDoubleNullSolution 3 Λ Q Ωw rw φw ∧ 1 ≤ K ∧
    ∀ p ∈ Q,
      K⁻¹*(|p.1|^(a+2)+|p.2|^m) ≤ partialV Q rw p ∧
      partialV Q rw p ≤ K*(|p.1|^(a+2)+|p.2|^m) ∧
      γapprox (p.1,fi p.2)/2 ≤ Ωw p/partialV Q rw p ∧
      Ωw p/partialV Q rw p ≤ 2*γapprox (p.1,fi p.2) ∧
      K⁻¹*|p.1|^a ≤ Ωw p ∧ Ωw p ≤ K*|p.1|^a ∧
      |rw p-|p.1|/2| ≤ Cᵣ*|p.1|^(a+2) ∧
      |partialU Q rw p+1/2| ≤ Cᵤ*|p.1|^(a+1) := by
  intro m w fi Q Ωw rw φw K hm hChart hStrip2Z0
  have hDiff := strip2G_actualChartC4 (a := a) E hVC hV0
  have hSol := (strip2G_actualChartSolution (a := a) E hu hVC hV0 hcover).1
  have hCoefficients := strip2G_actualChartCoefficients (a := a) E hu hVC hV0 hcover
  have hIncoming := (strip2G_actualChartTangential (a := a) E hu hVC hV0 hcover).1
  have hApos : 0 < A := one_pos.trans_le hA
  have hC : 1 ≤ 4*A^2 := by nlinarith [sq_nonneg (A-1)]
  have hAC : 2*A ≤ 4*A^2 := by nlinarith [sq_nonneg (A-1)]
  have hCK : 1 ≤ K := by
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB hC)
      (Real.one_le_rpow hB hm)
  refine ⟨hSol,hCK,?_⟩
  intro p hp
  let q := (p.1,fi p.2)
  have hq : q ∈ strip2 uIn t VC := ⟨hp.1,hp.2.1,hDiff.mapsTo_inv hp.2.2⟩
  have hqImage : (q.1,w q.2) = p := Prod.ext rfl (hDiff.rightInvOn hp.2.2)
  obtain ⟨hVlow,hVhigh,hγlow,hγhigh,hΩlow,hΩhigh,hRadius,hRadiusU⟩ := hStrip2Z0 q hq
  obtain ⟨hJlow,hJhigh,hVw,hwV⟩ := hChart q.2 hq.2.2
  have hwEq : w q.2 = p.2 := congrArg Prod.snd hqImage
  rw [hwEq] at hVw hwV
  obtain ⟨hVEq,hΩEq,hγEq⟩ := hCoefficients q hq
  change partialV Q rw (q.1,w q.2) = _ at hVEq
  change Ωw (q.1,w q.2) = _ at hΩEq
  change Ωw (q.1,w q.2)/partialV Q rw (q.1,w q.2) = _ at hγEq
  rw [hqImage] at hVEq hΩEq hγEq
  have hWeight : 0 ≤ |q.1|^(a+2)+|q.2|^m := by positivity
  have hVlow' : (4*A^2)⁻¹*(|q.1|^(a+2)+|q.2|^m) ≤
      partialV E.domainEps E.radiusEps q := by
    rw [div_eq_mul_inv, mul_comm] at hVlow
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hAC) hWeight).trans hVlow
  have hVhigh' := hVhigh.trans (mul_le_mul_of_nonneg_right hAC hWeight)
  rw [div_eq_mul_inv, mul_comm] at hΩlow
  obtain ⟨hVlowW,hVhighW,hΩlowW,hΩhighW⟩ :=
    strip2G_weightedJacobianTransfer hB hC hm (abs_nonneg q.1)
      (abs_nonneg q.2) (abs_nonneg p.2) hVw hwV hJlow hJhigh
      hVlow' hVhigh' hΩlow hΩhigh
  have hUEq : partialU Q rw p = partialU E.domainEps E.radiusEps q :=
    hIncoming p hp
  rw [hγEq,hVEq,hΩEq,hUEq]
  exact ⟨hVlowW,hVhighW,hγlow,hγhigh,hΩlowW,hΩhighW,hRadius,hRadiusU⟩


/-- Graph node BNCD-H5 (LAST6-CLOSE §3.2, items 1–2).
Apply STRIP2-Z0 on the full closed physical strip once the incoming
radius rows and the two bootstrap inequalities are available there.
The auxiliary exterior datum with endpoint zero restricts only its
cone data. Its domains, fields and derivative operators are those of
the supplied exterior development. The resulting weighted sizes hold
on that development's actual renormalized strip. -/
theorem bncdH5_strip2Z0_from_physical_incoming
    {n : ℕ} {c Λ C_N : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ))) (hCN : 0 ≤ C_N) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsR > 0, epsR ≤ 1/16 ∧
    ∃ K ≥ (1 : ℝ), ∃ Cᵣ : ℝ, ∃ Cᵤ : ℝ,
    ∀ uIn ∈ Ico (-U) 0, ∀ eps : ℝ,
      0 < eps → eps < epsR → eps < eps1 uIn → uIn < uEps eps →
      ∀ V0 ≥ (0 : ℝ),
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
          (epsilonVSeam n c Λ eps) V0),
      let t := uEps eps
      let VC := epsilonVSeam n c Λ eps
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      let G := strip2 uIn t VC
      let a := c^2
      let m := 2*(n : ℝ)-1
      let gEnd := fun V => E.OmegaEpsSq (t,V)/partialV E.domainEps E.radiusEps (t,V)
      let γapprox := stripGammaA Λ ((cEps c eps)^2) t gEnd
      let vApprox := stripDvRA Λ ((cEps c eps)^2) t gEnd
        (fun V => partialV E.domain E.radius (t,V))
      let w := tildeV eps a |t|
        (fun V => E.OmegaSq (t,V)/partialV E.domain E.radius (t,V))
      let fi := Function.invFunOn w (Icc VC 0)
      let Q := strip2 uIn t (w VC)
      let Ωw := fun p : ℝ × ℝ => E.OmegaEpsSq (p.1,fi p.2)*
        Real.exp (-coneLogJacobian E a (fi p.2))
      let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
      let φw := fun p : ℝ × ℝ => E.phiEps (p.1,fi p.2)
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc VC 0, V < 0 → E.radius (t,V) = D.radius (Eiib299.chartW n (t,V))) →
      (∀ V ∈ Icc VC 0, V < 0 → E.OmegaSq (t,V) = (2*(n : ℝ)*|V|^m)*
        D.OmegaSq (Eiib299.chartW n (t,V))) →
      G ⊆ E.domainEps →
      (∀ u ∈ Icc uIn t,
        |E.radiusEps (u,VC)-|u|/2| ≤ C_N*|u|^(a+2) ∧
        |partialU G E.radiusEps (u,VC)+1/2| ≤ C_N*|u|^2) →
      (∀ p ∈ G,
        0 < partialV E.domainEps E.radiusEps p ∧
        |Real.log ((E.OmegaEpsSq p/partialV E.domainEps E.radiusEps p)/γapprox p)| ≤ 1/2 ∧
        |Real.log (partialV E.domainEps E.radiusEps p/vApprox p)| ≤ 1/2) →
      IsDoubleNullSolution 3 Λ Q Ωw rw φw ∧
      ∀ p ∈ Q,
        K⁻¹*(|p.1|^(a+2)+|p.2|^m) ≤ partialV Q rw p ∧
        partialV Q rw p ≤ K*(|p.1|^(a+2)+|p.2|^m) ∧
        γapprox (p.1,fi p.2)/2 ≤ Ωw p/partialV Q rw p ∧
        Ωw p/partialV Q rw p ≤ 2*γapprox (p.1,fi p.2) ∧
        K⁻¹*|p.1|^a ≤ Ωw p ∧ Ωw p ≤ K*|p.1|^a ∧
        |rw p-|p.1|/2| ≤ Cᵣ*|p.1|^(a+2) ∧
        |partialU Q rw p+1/2| ≤ Cᵤ*|p.1|^(a+1) := by
  obtain ⟨UZ,hUZ,hUZ1,eZ,heZ,heZ1,A,hA,C,hC,zeroRows⟩ :=
    strip2Z0_fromPhysicalIncoming hn hΛ hc hCN
  obtain ⟨UW,hUW,B,hB,chartRows⟩ := strip2G_actualJacobianComparisons n hn Λ hΛ
  have hnReal : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hm : 0 ≤ 2*(n : ℝ)-1 := by linarith
  have hA4 : 1 ≤ 4*A^2 := by nlinarith [sq_nonneg (A-1)]
  have hK := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hB hA4)
    (Real.one_le_rpow hB hm)
  refine ⟨min UZ UW,lt_min hUZ hUW,(min_le_left _ _).trans hUZ1,eZ,heZ,heZ1,
    B*(4*A^2)*B^(2*(n : ℝ)-1),hK,2*A*(2+C),
    A+|Λ|/2*(4*A^2)*(1/2+2*A*(2+C)),?_⟩
  intro uIn huIn eps he heSmall he1 hu V0 hV0 D E t VC S G a m gEnd γapprox vApprox w fi Q
    Ωw rw φw hD hCenter hRadius hLapse hcover hIncoming hLogs
  have hVC := (rrP_actualVSeamUnit D E he).1
  have hUnique := strip2_uniqueDiffOn hu hVC
  have hSol := Model2.isDoubleNullSolution_mono E.solutionEps hcover hUnique
  have hV (p : ℝ × ℝ) (hp : p ∈ G) :
      partialV G E.radiusEps p = partialV E.domainEps E.radiusEps p :=
    Model2.partialV_subset hcover hUnique hp
      (E.solutionEps.2.2.2.1.differentiableOn (by norm_num) p (hcover hp))
  have hU (p : ℝ × ℝ) (hp : p ∈ G) :
      partialU G E.radiusEps p = partialU E.domainEps E.radiusEps p :=
    Model2.partialU_subset hcover hUnique hp
      (E.solutionEps.2.2.2.1.differentiableOn (by norm_num) p (hcover hp))
  let E0 : NonCollapsingExteriorData D (epsilonSeam c Λ eps) VC 0 :=
    { E with
      hVCV0 := hVC
      cone := fun x hx => E.cone x (Icc_subset_Icc le_rfl hV0 hx)
      coneEps := fun x hx => E.coneEps x (Icc_subset_Icc le_rfl hV0 hx)
      radius_data := fun x hx => E.radius_data x (Icc_subset_Icc le_rfl hV0 hx)
      scalar_data := fun x hx => E.scalar_data x (Icc_subset_Icc le_rfl hV0 hx)
      dRadius_pos := fun x hx => E.dRadius_pos x (Icc_subset_Icc le_rfl hV0 hx) }
  have huZ : uIn ∈ Ico (-UZ) 0 :=
    ⟨(neg_le_neg (min_le_left UZ UW)).trans huIn.1,huIn.2⟩
  have huW : uIn ∈ Ico (-UW) 0 :=
    ⟨(neg_le_neg (min_le_right UZ UW)).trans huIn.1,huIn.2⟩
  have hPhysical := zeroRows uIn huZ eps he heSmall he1 hu.le D E0
    hD hCenter hRadius hLapse uIn ⟨le_rfl,hu⟩ E.OmegaEpsSq E.radiusEps E.phiEps
    hSol hIncoming (fun p hp => by
      change 0 < partialV G E.radiusEps p ∧
        |Real.log ((E.OmegaEpsSq p/partialV G E.radiusEps p)/γapprox p)| ≤ 1/2 ∧
        |Real.log (partialV G E.radiusEps p/vApprox p)| ≤ 1/2
      rw [hV p hp]
      exact hLogs p hp)
  have hChart := chartRows c eps uIn V0 hc he (heSmall.trans_le (heZ1.trans (by norm_num)))
    huW hu.le hV0 D E hD hCenter hRadius hLapse
  have hTransfer := bncdH5_transport_strip2Z0_of_inputs (n := n) (a := a) E hu hVC hV0
    hcover hA hB γapprox hm hChart (fun p hp => by
      have h := hPhysical p hp
      rwa [hV p hp,hU p hp] at h)
  exact ⟨hTransfer.1,hTransfer.2.2⟩


/-- Graph node BNCD-H5 (LAST6-CLOSE §3.2, items 1–5).
The physical incoming rows and the closed bootstrap on one exterior
development give the weighted H5 inputs in its own renormalized chart.
The uniform cone threshold is decreased before choosing epsilon to
obtain nonnegative radius from the zeroth-order comparison. -/
theorem bncdH5_native_rows_from_physical_incoming
    {n : ℕ} {c Λ C_N : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ))) (L : ℝ) (hL : 0 < L) (hCN : 0 ≤ C_N) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsR > 0, epsR ≤ 1/16 ∧
    ∃ A ≥ (1 : ℝ),
    ∀ uIn ∈ Ico (-U) 0, ∀ eps : ℝ,
      0 < eps → eps < epsR → eps < eps1 uIn → uIn < uEps eps →
      ∀ V0 ≥ (0 : ℝ),
      ∀ (D : NonCollapsingInteriorData (uEps eps) eps Λ)
        (E : NonCollapsingExteriorData D (epsilonSeam c Λ eps)
          (epsilonVSeam n c Λ eps) V0),
      let t := uEps eps
      let VC := epsilonVSeam n c Λ eps
      let S := {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
      let G := strip2 uIn t VC
      let a := c^2
      let m := 2*(n : ℝ)-1
      let gEnd := fun V => E.OmegaEpsSq (t,V)/partialV E.domainEps E.radiusEps (t,V)
      let γapprox := stripGammaA Λ ((cEps c eps)^2) t gEnd
      let vApprox := stripDvRA Λ ((cEps c eps)^2) t gEnd
        (fun V => partialV E.domain E.radius (t,V))
      let w := tildeV eps a |t|
        (fun V => E.OmegaSq (t,V)/partialV E.domain E.radius (t,V))
      let fi := Function.invFunOn w (Icc VC 0)
      let Q := Icc uIn t ×ˢ Icc (w VC) 0
      let Ωw := fun p : ℝ × ℝ => E.OmegaEpsSq (p.1,fi p.2)*
        Real.exp (-coneLogJacobian E a (fi p.2))
      let rw := fun p : ℝ × ℝ => E.radiusEps (p.1,fi p.2)
      let φw := fun p : ℝ × ℝ => E.phiEps (p.1,fi p.2)
      IsDoubleNullSolution 2 Λ S D.OmegaSq D.radius D.phi →
      HasCenterData S (phiCenterLog c) D.OmegaSq D.radius D.phi →
      HasCurveCData c Λ uIn (regionI c Λ uIn) L D.OmegaSq D.radius D.phi →
      (∀ V ∈ Icc VC 0, V < 0 → E.radius (t,V) = D.radius (Eiib299.chartW n (t,V))) →
      (∀ V ∈ Icc VC 0, V < 0 → E.OmegaSq (t,V) = (2*(n : ℝ)*|V|^m)*
        D.OmegaSq (Eiib299.chartW n (t,V))) →
      (∀ V ∈ Icc VC 0, V < 0 → E.phi (t,V) = D.phi (Eiib299.chartW n (t,V))) →
      G ⊆ E.domainEps →
      (∀ u ∈ Icc uIn t,
        |partialU G E.phiEps (u,VC)| ≤ C_N*|u|^(-1 : ℝ) ∧
        |E.radiusEps (u,VC)-|u|/2| ≤ C_N*|u|^(a+2) ∧
        |partialU G E.radiusEps (u,VC)+1/2| ≤ C_N*|u|^2) →
      (∀ p ∈ G,
        0 < partialV E.domainEps E.radiusEps p ∧
        |Real.log ((E.OmegaEpsSq p/partialV E.domainEps E.radiusEps p)/γapprox p)| ≤ 1/2 ∧
        |Real.log (partialV E.domainEps E.radiusEps p/vApprox p)| ≤ 1/2) →
      IsDoubleNullSolution 3 Λ Q Ωw rw φw ∧
      ∀ p ∈ Q,
        |p.1|^a/A ≤ Ωw p ∧ Ωw p ≤ A*|p.1|^a ∧ 0 ≤ rw p ∧
        |rw p-|p.1|/2| ≤ A*|p.1|^(a+2) ∧
        |partialV Q rw p| ≤ A*(|p.1|^(a+2)+|p.2|^((2*n : ℕ)-1)) ∧
        |partialV Q φw p| ≤ A*(|p.1|^(a+1)+|p.2|^((n : ℕ)-1)*|p.1|^(-(1/2 : ℝ))) ∧
        |partialV Q (fun q => Real.log (Ωw q)) p| ≤
          A*(|p.1|^(a+1)+|p.2|^((n : ℝ)-1-(n : ℝ)/(a+2))) := by
  obtain ⟨UZ,hUZ,hUZ1,eZ,heZ,heZ1,K,hK,Cᵣ,Cᵤ,zRows⟩ :=
    bncdH5_strip2Z0_from_physical_incoming hn hΛ hc hCN
  obtain ⟨UG,hUG,_,eG,heG,_,CG,hCG,CJ,hCJ,CK,hCK,gRows⟩ :=
    strip2GJ_fromPhysicalIncoming hn hΛ hc L hL hCN
  let A := max K (max |Cᵣ| CG)
  have hKA : K ≤ A := le_max_left _ _
  have hCA : Cᵣ ≤ A := (le_abs_self _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hGA : CG ≤ A := (le_max_right _ _).trans (le_max_right _ _)
  have hA : 1 ≤ A := hK.trans hKA
  have hApos : 0 < A := one_pos.trans_le hA
  let U := min UZ (min UG (4*A)⁻¹)
  let e := min eZ eG
  refine ⟨U,lt_min hUZ (lt_min hUG (by positivity)),
    (min_le_left _ _).trans hUZ1,e,lt_min heZ heG,(min_le_left _ _).trans heZ1,A,hA,?_⟩
  intro uIn huIn eps he heSmall he1 hu V0 hV0 D E t VC S G a m gEnd γapprox vApprox w fi Q
    Ωw rw φw hD hCenter hCurve hRadius hLapse hScalar hcover hIncoming hLogs
  have huZ : uIn ∈ Ico (-UZ) 0 :=
    ⟨(neg_le_neg (min_le_left UZ _)).trans huIn.1,huIn.2⟩
  have huG : uIn ∈ Ico (-UG) 0 :=
    ⟨(neg_le_neg ((min_le_right UZ _).trans (min_le_left UG _))).trans huIn.1,huIn.2⟩
  have hZ := zRows uIn huZ eps he (heSmall.trans_le (min_le_left _ _)) he1 hu V0 hV0 D E
    hD hCenter hRadius hLapse hcover (fun u hu' => (hIncoming u hu').2) hLogs
  have hG := gRows uIn huG eps he (heSmall.le.trans (min_le_right _ _)) he1 V0 hV0 D E
    hD hCenter hRadius hCurve hScalar hLapse hcover hIncoming hLogs
  have hQ : Q = strip2 uIn t (w VC) := by
    ext p
    exact ⟨fun hp => ⟨hp.1.1,hp.1.2,hp.2⟩,fun hp => ⟨⟨hp.1,hp.2.1⟩,hp.2.2⟩⟩
  rw [hQ]
  refine ⟨hZ.1,?_⟩
  intro p hp
  obtain ⟨hRvLo,hRvHi,_,_,hOLo,hOHi,hErr,_⟩ := hZ.2 p hp
  obtain ⟨_,_,_,_,_,_,hPhi,hLog,_⟩ := hG.1.2.2.2 p hp
  have ha : 0 ≤ a := sq_nonneg c
  have hpNeg : p.1 < 0 := hp.2.1.trans_lt D.ha
  have hpAbs : |p.1| ≤ U := by
    rw [abs_of_neg hpNeg]
    exact (neg_le_neg hp.1).trans (by linarith only [huIn.1])
  have hpOne : |p.1| ≤ 1 := hpAbs.trans ((min_le_left _ _).trans hUZ1)
  have hShrink : |p.1| ≤ (4*A)⁻¹ :=
    hpAbs.trans ((min_le_right UZ _).trans (min_le_right UG _))
  have hQuarter : A*|p.1| ≤ 1/4 := by
    have := mul_le_mul_of_nonneg_left hShrink (show 0 ≤ 4*A by positivity)
    rw [mul_inv_cancel₀ (by positivity : 4*A ≠ 0)] at this
    linarith
  have hRerr : |rw p-|p.1|/2| ≤ A*|p.1|^(a+2) :=
    hErr.trans (mul_le_mul_of_nonneg_right hCA (by positivity))
  have hRquarter : |rw p-|p.1|/2| ≤ |p.1|/4 := by
    calc
      _ ≤ A*|p.1|^(a+2) := hRerr
      _ ≤ A*|p.1|^(2 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hpNeg.ne) hpOne (by linarith)) hApos.le
      _ = (A*|p.1|)*|p.1| := by rw [Real.rpow_two]; ring
      _ ≤ (1/4)*|p.1| := mul_le_mul_of_nonneg_right hQuarter (abs_nonneg _)
      _ = |p.1|/4 := by ring
  have hrNonneg : 0 ≤ rw p := by linarith [(abs_le.mp hRquarter).1,abs_nonneg p.1]
  have hRvNonneg : 0 ≤ partialV (strip2 uIn t (w VC)) rw p :=
    (by positivity : 0 ≤ K⁻¹*(|p.1|^(a+2)+|p.2|^m)).trans hRvLo
  have hmNat : ((2*n-1 : ℕ) : ℝ) = 2*(n : ℝ)-1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  have hnNat : ((n-1 : ℕ) : ℝ) = (n : ℝ)-1 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hUpper {C x y : ℝ} (hC : C ≤ A) (hy : 0 ≤ y) (hxy : x ≤ C*y) : x ≤ A*y :=
    hxy.trans (mul_le_mul_of_nonneg_right hC hy)
  refine ⟨?_,hUpper hKA (by positivity) hOHi,hrNonneg,hRerr,?_,?_,?_⟩
  · rw [div_eq_mul_inv,mul_comm]
    exact (mul_le_mul_of_nonneg_right (inv_anti₀ (one_pos.trans_le hK) hKA)
      (by positivity)).trans hOLo
  · rw [abs_of_nonneg hRvNonneg,← Real.rpow_natCast,hmNat]
    exact hUpper hKA (by positivity) hRvHi
  · rw [← Real.rpow_natCast,hnNat]
    rw [show (-(1 : ℝ)/2) = -(1/2 : ℝ) by ring] at hPhi
    exact hUpper hGA (by positivity) hPhi
  · exact hUpper hGA (by positivity) hLog

end CriticalCollapse.BnChainB
