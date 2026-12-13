module

public import CriticalCollapse.Proofs.Prio17.ChartCones

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.Prio17
open Set Model2 Bpx292 Geom
open BpChainC.General

/-- Graph node BP-PERT-LOC#exact-representations: R1-R6 and all outgoing/incoming identities on the actual
incoming coordinate chart. Its source domain is u in [0,vStar), exactly
where f and its inverse are defined (L.361-366). All matching, regularity,
positivity and density are derived from the actual developments.
No named unproved predecessor or singularity hypothesis is required. -/
theorem bpPertLoc_exactRepresentations_chart {p : ℕ} (hp : 2 ≤ p)
    {Λ R vStar : ℝ} (hΛ : Λ < 0) (hvStar : vStar ∈ Ioo 0 (2*R))
    {φ₀ : ℝ → ℝ} {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {q ∈ domainOfDependence R | q.1 < vStar})
    (lam : ℝ) (_hlam : lam ≠ 0)
    {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ R (BpChainC.General.phiLam p φ₀ vStar lam) D Ω2 r φ)
    (uTop sigma : ℝ) (huTop : uTop ∈ Ico (-vStar) 0)
    (hsigma : sigma ∈ Ioc 0 (2*R-vStar))
    (hKD : Icc (-vStar) uTop ×ˢ Icc 0 sigma ⊆ barD r0 vStar (D ∩ {q | q.1 < vStar}))
    (hrvL : ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 sigma,
      0 < partialV (barD r0 vStar (D ∩ {q | q.1 < vStar})) (barPull r0 vStar r) q)
    (hrv0 : ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 sigma,
      0 < partialV (barD r0 vStar D₀) (barPull r0 vStar r0) q) :
    let E0 := barD r0 vStar D₀
    let DB := barD r0 vStar (D ∩ {q | q.1 < vStar})
    let ΩBg := barO r0 vStar Ω0
    let ΩB := barO r0 vStar Ω2
    let rBg := barPull r0 vStar r0
    let rB := barPull r0 vStar r
    let φBg := barPull r0 vStar φ0Dev
    let φB := barPull r0 vStar φ
    let K := Icc (-vStar) uTop ×ˢ Icc 0 sigma
    let g0 := renormLapse E0 ΩBg rBg
    let gl := renormLapse DB ΩB rB
    let theta0 := renormDvPhi E0 rBg φBg
    let thetal := renormDvPhi DB rB φB
    let bl  := BpChainB.coneB (-Λ) (-vStar) DB ΩB rB
    (∀ q ∈ K,
      thetal q - theta0 q = Real.exp (bl q) *
        (lam * q.2 ^ p + ∫ t in (-vStar)..q.1, BpChainB.perturbationError (-Λ) E0 DB ΩBg rBg φBg ΩB rB φB (t,q.2) * Real.exp (-bl (t,q.2))) ∧
      partialV DB rB q / partialV E0 rBg q = Real.exp (-((-Λ) / 2) * ∫ t in (-vStar)..q.1,
        (rB (t,q.2) * gl (t,q.2) - rBg (t,q.2) * g0 (t,q.2))) ∧
      rB q - rBg q = (∫ t in (0 : ℝ)..q.2, (partialV DB rB (q.1,t) - partialV E0 rBg (q.1,t))) ∧
      Real.log (gl q) - Real.log (g0 q) = (∫ t in (0 : ℝ)..q.2,
        (thetal (q.1,t) ^ 2 * partialV DB rB (q.1,t) - theta0 (q.1,t) ^ 2 * partialV E0 rBg (q.1,t))) ∧
      partialU DB rB q - partialU E0 rBg q = (∫ t in (0 : ℝ)..q.2,
        (-((-Λ) / 2) * rB (q.1,t) * gl (q.1,t) * partialV DB rB (q.1,t) -
          (-((-Λ) / 2) * rBg (q.1,t) * g0 (q.1,t) * partialV E0 rBg (q.1,t)))) ∧
      Real.sqrt (rB q) * partialU DB φB q - Real.sqrt (rBg q) * partialU E0 φBg q =
        -(∫ t in (0 : ℝ)..q.2, (partialU DB rB (q.1,t) * partialV DB rB (q.1,t) * thetal (q.1,t) / (2 * rB (q.1,t)) -
          partialU E0 rBg (q.1,t) * partialV E0 rBg (q.1,t) * theta0 (q.1,t) / (2 * rBg (q.1,t))))) ∧
      (∀ v ∈ Icc 0 sigma, rB ((-vStar),v) - rBg ((-vStar),v) = 0 ∧
        partialV DB rB ((-vStar),v) - partialV E0 rBg ((-vStar),v) = 0 ∧ thetal ((-vStar),v) - theta0 ((-vStar),v) = lam * v ^ p) ∧
      ∀ u ∈ Icc (-vStar) uTop,
        rB (u,0) - rBg (u,0) = 0 ∧
        partialV DB rB (u,0) - partialV E0 rBg (u,0) = 0 ∧
        thetal (u,0) - theta0 (u,0) = 0 ∧
        gl (u,0) - g0 (u,0) = 0 ∧
        partialU DB rB (u,0) - partialU E0 rBg (u,0) = 0 ∧
        Real.sqrt (rB (u,0)) * partialU DB φB (u,0) -
          Real.sqrt (rBg (u,0)) * partialU E0 φBg (u,0) = 0 ∧
        bl (u,0) - BpChainB.coneB (-Λ) (-vStar) E0 ΩBg rBg (u,0) = 0 := by
  dsimp only
  let E0 := barD r0 vStar D₀
  let DB := barD r0 vStar (D ∩ {q | q.1 < vStar})
  let ΩBg := barO r0 vStar Ω0
  let ΩB := barO r0 vStar Ω2
  let rBg := barPull r0 vStar r0
  let rB := barPull r0 vStar r
  let φBg := barPull r0 vStar φ0Dev
  let φB := barPull r0 vStar φ
  let K := Icc (-vStar) uTop ×ˢ Icc 0 sigma
  have hDu0 : ∀ q ∈ D₀, q.1 < vStar := by
    intro q hq
    rw [hD₀Dom] at hq
    exact hq.2
  have hd0 : BpChainC.General.phiLam p φ₀ vStar 0 = φ₀ := by
    funext x
    simp [BpChainC.General.phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ R (BpChainC.General.phiLam p φ₀ vStar 0) D₀ Ω0 r0 φ0Dev :=
    hd0.symm ▸ hm0
  have hcov0 := BpChainC.General.bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm00 hDu0
  let DC := D ∩ {q : ℝ × ℝ | q.1 < vStar}
  have hdC : IsDevelopment 3 Λ R (BpChainC.General.phiLam p φ₀ vStar lam) DC Ω2 r φ :=
    development_before hvStar.1 hm.1
  have hDuC : ∀ q ∈ DC, q.1 < vStar := fun _ hq => hq.2
  have ha := bpRed_agreement hΛ hvStar ⟨hD₀Dom,hm0⟩ lam hm
  have hj := bpRed_firstDerivatives hΛ hvStar ⟨hD₀Dom,hm0⟩ lam hm
  have hlineC : ∀ u ∈ Ico 0 vStar, (u,vStar) ∈ DC ∧
      Ω2 (u,vStar)=Ω0 (u,vStar) ∧ r (u,vStar)=r0 (u,vStar) ∧ φ (u,vStar)=φ0Dev (u,vStar) :=
    fun u hu => ⟨⟨(ha.2 u hu).1,hu.2⟩,(ha.2 u hu).2⟩
  have hcovL := bpGauge_covariance_development hΛ hvStar hD₀Dom hm0 hdC hDuC
  have hs0 : IsDoubleNullSolution 2 (-(-Λ)) E0 ΩBg rBg φBg := by
    simpa only [neg_neg] using BpChainA.solution_two_of_three hcov0.1
  have hsL : IsDoubleNullSolution 2 (-(-Λ)) DB ΩB rB φB := by
    simpa only [neg_neg] using BpChainA.solution_two_of_three hcovL.1
  have hE := BpChainC.bar_background_domain hΛ hvStar hm0 hD₀Dom
  have hKE : K ⊆ E0 := by
    intro q hq
    change q ∈ barD r0 vStar D₀
    rw [hE]
    exact ⟨⟨hq.1.1,hq.1.2.trans_lt huTop.2⟩,hq.2.1,hq.2.2.trans hsigma.2⟩
  have hline0 : ∀ u ∈ Ico 0 vStar, (u,vStar) ∈ D₀ ∧
      Ω0 (u,vStar)=Ω0 (u,vStar) ∧ r0 (u,vStar)=r0 (u,vStar) ∧ φ0Dev (u,vStar)=φ0Dev (u,vStar) := by
    intro u hu
    exact ⟨by rw [hD₀Dom]; exact ⟨⟨hu.1,hu.2.le,hvStar.2.le⟩,hu.2⟩,rfl,rfl,rfl⟩
  have hnL := bpGauge_coneNormalizations_development hΛ hvStar hD₀Dom hm0 hdC hlineC
  have hn0 := BpChainC.General.bpGauge_coneNormalizations_of_reduction hΛ hvStar hD₀Dom hm0 hm00 hline0
  obtain ⟨hf,-⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hm0.1 hD₀Dom
  have hfields : ∀ u ∈ Ico (-vStar) 0,
      ΩB (u,0)=ΩBg (u,0) ∧ rB (u,0)=rBg (u,0) ∧ φB (u,0)=φBg (u,0) := by
    intro u hu
    have hz := hf.mapsTo_inv hu
    have heq := (ha.2 (incomingInverse r0 vStar u) hz).2
    dsimp only [ΩB,ΩBg,barO,rB,rBg,φB,φBg,barPull]
    simp only [zero_add]
    exact ⟨by rw [heq.1],heq.2.1,heq.2.2⟩
  have hdv : ∀ u ∈ Ico (-vStar) 0,
      partialV DB rB (u,0)=partialV E0 rBg (u,0) := by
    intro u hu
    let z := incomingInverse r0 vStar u
    have hz : z ∈ Ico 0 vStar := hf.mapsTo_inv hu
    have hmap : barMap r0 vStar (z,vStar) = (u,0) := by
      simp only [barMap,hf.rightInvOn hu,sub_self,z]
    have hpQ : (z,vStar) ∈ domainOfDependence (vStar/2) \ {(vStar,vStar)} := by
      refine ⟨⟨hz.1,hz.2.le,by linarith⟩,?_⟩
      intro he
      exact hz.2.ne (congrArg Prod.fst he)
    have heq := (hj (z,vStar) hpQ).2.1.2
    have heqC : partialV DC r (z,vStar) = partialV D₀ r0 (z,vStar) :=
      (partialV_subset (inter_subset_left : DC ⊆ D) hdC.2.2.2.2.2.1.2.1
        (hlineC z hz).1 (hm.1.2.2.2.2.2.1.2.2.2.1.differentiableOn (by norm_num)
          (z,vStar) (ha.2 z hz).1)).trans heq
    have hcL := (hcovL.2 (z,vStar) (hlineC z hz).1 le_rfl).2.2.1
    have hc0 := (hcov0.2 (z,vStar) (hline0 z hz).1 le_rfl).2.2.1
    rw [hmap] at hcL hc0
    exact hcL.trans (heqC.trans hc0.symm)
  have hR := BpChainB.exact_representations_of_cone_values huTop hsigma.1 hsL hs0 hKD hKE
    (fun q hq => BpChainC.bar_mem_closure_interior hΛ hvStar hm0 hD₀Dom hdC hDuC (hKD hq))
    (fun q hq => BpChainC.bar_mem_closure_interior hΛ hvStar hm0 hD₀Dom hm0.1 hDu0 (hKE hq))
    (fun q hq => bar_radius_pos hΛ hvStar hm0 hD₀Dom hdC hDuC (hKD hq))
    (fun q hq => bar_radius_pos hΛ hvStar hm0 hD₀Dom hm0.1 hDu0 (hKE hq))
    hrvL hrv0 (fun u hu => (hnL.1 u hu).1) (fun u hu => (hn0.1 u hu).1) hfields hdv
    (fun v hv => by have hh := (hnL.2.1 v ⟨hv.1,hv.2.trans hsigma.2⟩).2; linarith)
    (fun v hv => by have hh := (hn0.2.1 v ⟨hv.1,hv.2.trans hsigma.2⟩).2; linarith)
    (fun v hv => theta_bar_cone_shift_development hp hΛ hvStar hm0 hD₀Dom lam hdC hDuC
      ⟨hv.1,hv.2.trans hsigma.2⟩)

  have hmatch := BpChainB.incoming_cone_matching hsL hs0
    (fun u hu => (hnL.1 u hu).1) (fun u hu => (hn0.1 u hu).1) hfields hdv
  have herr0 : ∀ u ∈ Ico (-vStar) 0,
      BpChainB.perturbationError (-Λ) E0 DB ΩBg rBg φBg ΩB rB φB (u,0) = 0 := by
    intro u hu
    obtain ⟨hr,hg,_,hs⟩ := hmatch u hu
    have hsq : Real.sqrt (rBg (u,0)) ≠ 0 :=
      (Real.sqrt_pos.mpr (bar_radius_pos hΛ hvStar hm0 hD₀Dom hm0.1 hDu0 (hn0.1 u hu).1)).ne'
    rw [hr] at hs
    have hpu := mul_left_cancel₀ hsq hs
    simp only [BpChainB.perturbationError,hr,hg,hpu,sub_self,mul_zero,zero_mul]
  refine ⟨hR.1,hR.2,?_⟩
  intro u hu
  have hui : u ∈ Ico (-vStar) 0 := ⟨hu.1,hu.2.trans_lt huTop.2⟩
  have hzero : (u,(0 : ℝ)) ∈ K := ⟨hu,le_rfl,hsigma.1.le⟩
  obtain ⟨hr,hg,hdu,hphi⟩ := hmatch u hui
  have hi : (∫ t in (-vStar)..u,
      BpChainB.perturbationError (-Λ) E0 DB ΩBg rBg φBg ΩB rB φB (t,0) *
        Real.exp (-BpChainB.coneB (-Λ) (-vStar) DB ΩB rB (t,0))) = 0 := by
    calc
      _ = ∫ _t in (-vStar)..u, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hu.1] at ht
        dsimp only
        rw [herr0 t ⟨ht.1,ht.2.trans_lt hui.2⟩,zero_mul]
      _ = 0 := by simp
  have ht0 := (hR.1 (u,0) hzero).1
  have htzero : renormDvPhi DB rB φB (u,0)-renormDvPhi E0 rBg φBg (u,0)=0 := by
    simpa only [hi,zero_pow (by omega : p ≠ 0),mul_zero,add_zero] using ht0
  refine ⟨sub_eq_zero.mpr hr,sub_eq_zero.mpr (hdv u hui),htzero,
    sub_eq_zero.mpr hg,sub_eq_zero.mpr hdu,sub_eq_zero.mpr hphi,?_⟩
  apply sub_eq_zero.mpr
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hu.1] at ht
  have hti : t ∈ Ico (-vStar) 0 := ⟨ht.1,ht.2.trans_lt hui.2⟩
  change (-Λ)/2*rB (t,0)*renormLapse DB ΩB rB (t,0) =
    (-Λ)/2*rBg (t,0)*renormLapse E0 ΩBg rBg (t,0)
  rw [(hmatch t hti).1,(hmatch t hti).2.1]

end CriticalCollapse.Prio17
