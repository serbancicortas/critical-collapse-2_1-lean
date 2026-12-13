module

public import CriticalCollapse.Proofs.BnChainA.CommonConeRay
public import CriticalCollapse.Proofs.BnChainA.CommonConeJets
public import CriticalCollapse.Proofs.BnChainA.SourceConeMixedData
public import CriticalCollapse.Proofs.CovRootA.Chart
public import CriticalCollapse.Proofs.CentreGauge2.Centre

@[expose] public section
namespace CriticalCollapse.FrontierGT

open Set Eps290 DoubleNull B0 BnChainA Gcc258 LocRi191 Elem CentreExt
open scoped ContDiff

/-- Graph node GT-CONT-DM6. Transform the
closed-cone Ray equation and its regularity by the actual inverse Jacobian. -/
private theorem rayInChart {H F : ℝ → ℝ} {T S : Set ℝ}
    (d : IsIncrDiffeoOn 4 H F T S) {r Ω φ : ℝ → ℝ}
    (hr : ContDiffOn ℝ 4 r T) (hΩ : ContDiffOn ℝ 3 Ω T) (hφ : ContDiffOn ℝ 3 φ T)
    (hΩpos : ∀ V ∈ T, 0 < Ω V) (hSlope : ∀ V ∈ T, 0 < derivWithin r T V)
    (hRay : ∀ V ∈ T,
      derivWithin (fun V => Real.log (Ω V)) T V * derivWithin r T V =
        derivWithin (derivWithin r T) T V + r V * (derivWithin φ T V)^2) :
    let rc := r ∘ F
    let pc := φ ∘ F
    let wc := fun ξ => Real.log (derivWithin F S ξ * Ω (F ξ))
    ContDiffOn ℝ 4 rc S ∧ ContDiffOn ℝ 3 pc S ∧ ContDiffOn ℝ 3 wc S ∧
    (∀ ξ ∈ S, 0 < derivWithin rc S ξ) ∧
    ∀ ξ ∈ S, derivWithin wc S ξ * derivWithin rc S ξ =
      derivWithin (derivWithin rc S) S ξ + rc ξ * (derivWithin pc S ξ)^2 := by
  intro rc pc wc
  have hS : UniqueDiffOn ℝ S := d.symm.uniqueDiffOn
  have hT : UniqueDiffOn ℝ T := d.uniqueDiffOn
  have hG : ContDiffOn ℝ 4 F S := d.contDiffOn_inv
  have hg : DifferentiableOn ℝ F S := hG.differentiableOn (by norm_num)
  have hJ : ContDiffOn ℝ 3 (derivWithin F S) S := hG.derivWithin hS (by norm_num)
  have hJpos (ξ : ℝ) (hξ : ξ ∈ S) : 0 < derivWithin F S ξ :=
    d.symm.derivWithin_pos (by norm_num) hξ
  have hOlog : ContDiffOn ℝ 3 (fun V => Real.log (Ω V)) T :=
    hΩ.log (fun V hV => (hΩpos V hV).ne')
  have hwC : ContDiffOn ℝ 3 wc S :=
    (hJ.mul (hΩ.comp (hG.of_le (by norm_num)) d.mapsTo_inv)).log
      (fun ξ hξ => (mul_pos (hJpos ξ hξ) (hΩpos _ (d.mapsTo_inv hξ))).ne')
  have hrc : ContDiffOn ℝ 4 rc S := hr.comp hG d.mapsTo_inv
  have hpc : ContDiffOn ℝ 3 pc S := hφ.comp (hG.of_le (by norm_num)) d.mapsTo_inv
  have slope (ξ : ℝ) (hξ : ξ ∈ S) : 0 < derivWithin rc S ξ := by
    have hd := ((hr.differentiableOn (by norm_num) (F ξ) (d.mapsTo_inv hξ)).hasDerivWithinAt.comp
      ξ (hg ξ hξ).hasDerivWithinAt d.mapsTo_inv).derivWithin (hS ξ hξ)
    rw [show derivWithin rc S ξ = _ from hd]
    exact mul_pos (hSlope _ (d.mapsTo_inv hξ)) (hJpos ξ hξ)
  refine ⟨hrc,hpc,hwC,slope,?_⟩
  have hCov := raychaudhuriCoefficient_change hS hT (0:ℝ)
    (hr.of_le (by norm_num)) (hφ.of_le (by norm_num)) (hG.of_le (by norm_num))
    d.mapsTo_inv (fun ξ hξ => (hSlope _ (d.mapsTo_inv hξ)).ne')
    (fun ξ hξ => (hJpos ξ hξ).ne')
  intro ξ hξ
  have hGp := d.mapsTo_inv hξ
  have hOld' : derivWithin (fun V => Real.log (Ω V)) T (F ξ) =
      raychaudhuriCoefficient T 0 r φ (F ξ) := by
    simpa [raychaudhuriCoefficient] using (eq_div_iff (hSlope _ hGp).ne').mpr (hRay _ hGp)
  have hLogJ := (((hJ.differentiableOn (by norm_num)) ξ hξ).hasDerivWithinAt).log
    (hJpos ξ hξ).ne'
  have hLogΩ := ((hOlog.differentiableOn (by norm_num) _ hGp).hasDerivWithinAt.comp
    ξ (hg ξ hξ).hasDerivWithinAt d.mapsTo_inv)
  have hLogCov (y : ℝ) (hy : y ∈ S) :
      wc y = Real.log (derivWithin F S y) + Real.log (Ω (F y)) :=
    Real.log_mul (hJpos y hy).ne' (hΩpos _ (d.mapsTo_inv hy)).ne'
  have hLog := ((hLogJ.add hLogΩ).congr (fun y hy => hLogCov y hy)
    (hLogCov ξ hξ)).derivWithin (hS ξ hξ)
  have hEq : derivWithin wc S ξ = raychaudhuriCoefficient S 0 rc pc ξ := by
    rw [hLog,hCov ξ hξ,hOld']
    ring
  simpa [raychaudhuriCoefficient, sq] using (eq_div_iff (slope ξ hξ).ne').mp hEq


/-- Graph node GT-CONT-DM6. In any smooth
increasing outgoing chart equal to the normalized v chart through vc,
the actual physical cone and its vertex jets give (DM1)–(DM3). -/
theorem gtContDm6_mixedCone {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn a vc V0 X eps : ℝ} (hΛ : Λ < 0) (hu : uIn < a)
    (ha : a < vc) (hc : vc < 0) (hV0 : 0 ≤ V0)
    {H F : ℝ → ℝ}
    (hChart : IsIncrDiffeoOn 4 H F (Icc (b0VGamma n a) V0) (Icc a X))
    (hH : ∀ v ≤ vc, H (b0Vchart n v) = v)
    {Ωb rb φb : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ (b0D uIn) Ωb rb φb)
    (hCenter : HasCenterData (b0D uIn) (fun t => -b0c n * Real.log (-t)) Ωb rb φb)
    {O R P G : ℝ → ℝ}
    (hData : ∀ V ∈ Ico (b0VGamma n a) 0,
      R V = rb (a,GammaCe.inverseOutgoingChart n V))
    (hScalar : ∀ V ∈ Ico (b0VGamma n a) 0,
      P V = (1-eps)*φb (a,GammaCe.inverseOutgoingChart n V))
    (hO : O a = 1)
    (hGneg : ∀ V ∈ Ico (b0VGamma n a) 0,
      G V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*O (GammaCe.inverseOutgoingChart n V))
    (hR : ContDiffOn ℝ 4 R (Icc (b0VGamma n a) V0))
    (hP : ContDiffOn ℝ 3 P (Icc (b0VGamma n a) V0))
    (hG : ContDiffOn ℝ 3 G (Icc (b0VGamma n a) V0))
    (hPos : ∀ V ∈ Icc (b0VGamma n a) V0, 0 < G V)
    (hSlope : ∀ V ∈ Icc (b0VGamma n a) V0, 0 < derivWithin R (Icc (b0VGamma n a) V0) V)
    (hRay : ∀ V ∈ Icc (b0VGamma n a) V0,
      derivWithin (fun V => Real.log (G V)) (Icc (b0VGamma n a) V0) V *
        derivWithin R (Icc (b0VGamma n a) V0) V =
        derivWithin (derivWithin R (Icc (b0VGamma n a) V0)) (Icc (b0VGamma n a) V0) V +
        R V*(derivWithin P (Icc (b0VGamma n a) V0) V)^2) :
    let A := fun t => -((1-eps)*b0c n)*Real.log (-t)
    let XL := fun ξ => (R (F ξ),Real.log (derivWithin F (Icc a X) ξ*G (F ξ)),P (F ξ))
    ∃ η > 0, η < vc-a ∧ ∃ Ω r φ : ℝ × ℝ → ℝ,
      MixedData 3 Λ uIn a X η A XL Ω r φ := by
  intro A XL
  let T := Icc (b0VGamma n a) V0
  let S := Icc a X
  let rc := R ∘ F
  let wc := fun ξ => Real.log (derivWithin F S ξ*G (F ξ))
  let fc := P ∘ F
  have hn1 : 1 ≤ n := by omega
  have ha0 := ha.trans hc
  have hToT {v : ℝ} (hv : v ∈ Icc a vc) : b0Vchart n v ∈ T :=
    ⟨(b0Vchart_le_iff hn1 ha0 (hv.2.trans_lt hc)).mpr hv.1,
      (b0Vchart_neg (hv.2.trans_lt hc)).le.trans hV0⟩
  have hvcS : vc ∈ S := by
    have hv : vc ∈ Icc a vc := ⟨ha.le,le_rfl⟩
    simpa only [hH vc le_rfl] using hChart.mapsTo (hToT hv)
  have hX : vc ≤ X := hvcS.2
  have hSub : Icc a vc ⊆ S := Icc_subset_Icc le_rfl hX
  have hInv : EqOn F (b0Vchart n) (Icc a vc) := fun v hv => by
    simpa only [hH v hv.2] using hChart.leftInvOn (hToT hv)
  obtain ⟨cr,cf,cw,hDer,hRayξ⟩ := rayInChart hChart hR hG hP hPos hSlope hRay
  have hRadius : EqOn rc (fun v => rb (a,v)) (Icc a vc) := by
    intro v hv
    have hv0 := hv.2.trans_lt hc
    change R (F v) = _
    rw [hInv hv]
    simpa only [bnc01_power_inverse hn1 hv0] using
      hData _ ⟨(hToT hv).1,b0Vchart_neg hv0⟩
  have hPhi : EqOn fc (fun v => (1-eps)*φb (a,v)) (Icc a vc) := by
    intro v hv
    have hv0 := hv.2.trans_lt hc
    change P (F v) = _
    rw [hInv hv]
    simpa only [bnc01_power_inverse hn1 hv0] using
      hScalar _ ⟨(hToT hv).1,b0Vchart_neg hv0⟩
  have hva : a ∈ Icc a vc := ⟨le_rfl,ha.le⟩
  have hJac := CovRootA.centreChartJacobian hn ha0
  have hF' : derivWithin F S a = deriv (b0VGamma n) a := by
    rw [← derivWithin_subset hSub (uniqueDiffOn_Icc ha a hva)
      (hChart.contDiffOn_inv.differentiableOn (by norm_num) a (hSub hva)),
      derivWithin_congr hInv (hInv hva)]
    exact hJac.2.1.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc ha a hva)
  have hCast : ((2*n-1:ℕ):ℝ) = 2*(n:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]
    norm_num
  have hw0 : wc a = 0 := by
    change Real.log (derivWithin F S a*G (F a)) = 0
    rw [hF',hInv hva,hGneg _ ⟨(hToT hva).1,b0Vchart_neg ha0⟩,
      bnc01_power_inverse hn1 ha0,hO,mul_one,hCast,mul_comm]
    change Real.log ((2*(n:ℝ)*|b0VGamma n a|^(2*(n:ℝ)-1)) *
      deriv (b0VGamma n) a) = 0
    rw [hJac.2.2,Real.log_one]
  obtain ⟨hr0,hr1,hr2,hr3,hr4,hp0,hp1,hp2,hp3⟩ :=
    bndO1_common_cone_jets (ε := eps) hΛ hu ha hc hX hSol hCenter cr cf hRadius hPhi
  have hA : ContDiffOn ℝ ∞ A (Icc uIn a) :=
    contDiffOn_const.mul (contDiffOn_id.neg.log (fun t ht => (neg_pos.mpr (ht.2.trans_lt ha0)).ne'))
  obtain ⟨δ,hδ,Ω,r,φ,hMixed,_⟩ :=
    bndO1_mixed_data_from_cone hΛ hu (ha.trans_le hX) hA cr cw cf hw0 hr0 hr1 hr2 hr3 hr4
      hp0 hp1 hp2 hp3 (fun v hv => by simpa only [sq] using hRayξ v hv) hDer
  let η := min δ ((vc-a)/2)
  have hη : 0 < η := lt_min hδ (by linarith)
  have hηδ : η ≤ δ := min_le_left _ _
  have hleft : uIn ≤ a-η := by linarith [hMixed.eta_left]
  have hright : a+η ≤ X := by linarith [hMixed.eta_right]
  have hSubset : Geom.kM (a-η) a (a+η) ⊆ Geom.kM (a-δ) a (a+δ) := by
    intro p hp
    exact ⟨by linarith [hp.1],hp.2.1,hp.2.2.1,by linarith [hp.2.2.2]⟩
  have hUnique := gtContU_uniqueDiff_kM (by linarith : a-η < a) (by linarith : a < a+η)
  refine ⟨η,hη,?_,Ω,r,φ,?_⟩
  · have h := min_le_right δ ((vc-a)/2)
    linarith only [show η ≤ (vc-a)/2 from h,ha]
  refine { hMixed with
    eta_pos := hη
    eta_left := hleft
    eta_right := hright
    corner_solution := Model2.isDoubleNullSolution_mono hMixed.corner_solution hSubset hUnique
    corner_positive := fun p hp => hMixed.corner_positive p (hSubset hp)
    corner_centre := ?_
    corner_cone := fun v hv => hMixed.corner_cone v ⟨hv.1,by linarith [hv.2]⟩ }
  intro t ht
  have hp : (t,t) ∈ Geom.kM (a-η) a (a+η) :=
    ⟨ht.1,ht.2,le_rfl,by linarith [ht.2]⟩
  obtain ⟨hr0',hrV,hΩ,hφ⟩ := hMixed.corner_centre t ⟨by linarith [ht.1],ht.2⟩
  refine ⟨hr0',?_,hΩ,hφ⟩
  rw [Model2.partialV_subset hSubset hUnique hp
    (hMixed.corner_solution.2.2.2.1.differentiableOn (by norm_num) _ (hSubset hp))]
  exact hrV


/-- Graph node GT-CONT-DM6 ( and L.575).
On the left triangle the corner solution has the normalized centre
identities and agrees with the centre solution for the same scalar datum. -/
theorem gtContDm6_cornerCentre {Λ uIn a X η : ℝ}
    {A : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (h : MixedData 3 Λ uIn a X η A XL Ω r φ) :
    let D := Geom.kM (a-η) a (a+η)
    let T := centreTriangle (a-η) a
    (∀ t ∈ Icc (a-η) a, partialU D r (t,t) = -1/2 ∧ hawkingMass Λ D Ω r (t,t) = 0) ∧
    ∀ centreΩ centrer centreφ : ℝ × ℝ → ℝ, IsDoubleNullSolution 2 Λ T centreΩ centrer centreφ →
      (∀ p ∈ T, p.1 < p.2 → 0 < centrer p) →
      (∀ t ∈ Icc (a-η) a, centrer (t,t) = 0 ∧ partialV T centrer (t,t) = 1/2 ∧
        centreΩ (t,t) = 1 ∧ centreφ (t,t) = A t) →
      EqOn Ω centreΩ T ∧ EqOn r centrer T ∧ EqOn φ centreφ T := by
  intro D T
  have hη := h.eta_pos
  have hlt : a-η < a := by linarith
  have hd (t : ℝ) (ht : t ∈ Icc (a-η) a) : (t,t) ∈ D :=
    ⟨ht.1,ht.2,le_rfl,by linarith [ht.2]⟩
  have sub : T ⊆ D := fun p hp =>
    ⟨hp.1,hp.2.1.trans hp.2.2,hp.2.1,by linarith [hp.2.2]⟩
  have hnorm : Model2.IsCenterNormalized D r := by
    refine ⟨?_,fun t ht => (h.corner_centre t ⟨ht.1,ht.2.1⟩).2.1⟩
    ext p
    constructor
    · rintro ⟨hp,hzero⟩
      by_contra hdiag
      exact (h.corner_positive p hp (fun he => hdiag ⟨hp,he⟩)).ne' hzero
    · rintro ⟨hp,he⟩
      obtain ⟨u,v⟩ := p
      change u = v at he
      subst v
      exact ⟨hp,(h.corner_centre u ⟨hp.1,hp.2.1⟩).1⟩
  have hsegments : BPIds2.HasCentreSegments D := by
    intro t ht
    by_cases hb : t < a
    · refine ⟨a-t,sub_pos.mpr hb,Or.inl ?_⟩
      intro s hs
      exact hd _ ⟨by linarith [ht.1,hs.1],by linarith [hs.2]⟩
    · refine ⟨t-(a-η),by linarith [ht.2.1],Or.inr ?_⟩
      intro s hs
      exact hd _ ⟨by linarith [hs.2],by linarith [ht.2.1,hs.1]⟩
  refine ⟨?_,?_⟩
  · intro t ht
    exact CentreGauge2.centreGauge_radiusAndMass h.corner_solution.2.1
      (h.corner_solution.2.2.2.1.differentiableOn (by norm_num)) hnorm hsegments
      (fun s hs => (h.corner_centre s ⟨hs.1,hs.2.1⟩).2.2.1) (hd t ht)
  · intro centreΩ centrer centreφ hReference hReferencepos hReferencecentre
    have hT := uniqueDiffOn_centreTriangle hlt
    have hSol := gtContU_solution_two (Model2.isDoubleNullSolution_mono h.corner_solution sub hT)
    have hRv : ∀ t ∈ Icc (a-η) a, partialV T r (t,t) = 1/2 := by
      intro t ht
      have hp : (t,t) ∈ T := ⟨ht.1,le_rfl,ht.2⟩
      rw [Model2.partialV_subset sub hT hp
        (h.corner_solution.2.2.2.1.differentiableOn (by norm_num) _ (sub hp))]
      exact (h.corner_centre t ht).2.1
    exact Bnc181.bnc04_centreTriangle_eq hΛ hlt hSol hReference
      (fun p hp hp' => h.corner_positive p (sub hp) (ne_of_lt hp')) hReferencepos
      (fun t ht => (h.corner_centre t ht).1) (fun t ht => (hReferencecentre t ht).1)
      hRv (fun t ht => (hReferencecentre t ht).2.1)
      (fun t ht => (h.corner_centre t ht).2.2.1) (fun t ht => (hReferencecentre t ht).2.2.1)
      (fun t ht => ((h.corner_centre t ht).2.2.2).trans (hReferencecentre t ht).2.2.2.symm)

end CriticalCollapse.FrontierGT
