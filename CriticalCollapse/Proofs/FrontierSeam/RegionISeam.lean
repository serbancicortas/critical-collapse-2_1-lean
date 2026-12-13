module

public import CriticalCollapse.Proofs.FrontierSeam.TraceTransport
public import CriticalCollapse.Proofs.FrontierSeam.SameDevelopment
public import CriticalCollapse.Proofs.RrChainA.ClippedFullSource
public import CriticalCollapse.Proofs.RrChainA.RegionIFourthRowsSource
public import CriticalCollapse.Proofs.RrChainA.CenterSource
public import CriticalCollapse.Proofs.Prio9.MixedCorner
public import CriticalCollapse.Proofs.Prio9.MixedCornerUniform
public import CriticalCollapse.Proofs.BnChainA.CornerFromLandedSolution
public import CriticalCollapse.Proofs.BnChainA.CanonicalSourceJets
public import CriticalCollapse.Proofs.Model2.Displays
public import CriticalCollapse.Proofs.NonColl.FullWidth
public import CriticalCollapse.Proofs.Ode4.BN08RadiusJets
public import CriticalCollapse.Proofs.Prio12.BackgroundConeIdentification

@[expose] public section

namespace CriticalCollapse.FrontierSeam
open Set B0 B0x287 Model2 DoubleNull NCData Elem Ri211 RrChainA Rrx294 MiscBGB GammaCe

/-- Graph node SEAM-C3-RI (RR64B-CLOSE §§2.1–2.3): on the actual closed
Region I sides of the prescribed perturbation, the outgoing scalar and
log-lapse jets through order three and the outgoing radius jets through
order four match. The same fields have classical mixed regularity through
order three across the entire Region I ray, including its curve endpoint. -/
theorem seamC3RI {n : ℕ} (hn : 4 ≤ n) {Λ : ℝ} (hΛ : Λ < 0) :
    ∃ U > 0, ∃ epsRR > 0, epsRR ≤ 1/(200*(n:ℝ)^2) ∧
      ∀ c : ℝ, c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) →
      ∀ uIn ∈ Ico (-U) (0:ℝ), ∀ eps ∈ Ioo (0:ℝ) (min epsRR (eps1 uIn)),
      ∀ V₀ > 0, ∀ Ωb rb φb Ω r φ : ℝ × ℝ → ℝ,
      let a := uEps eps
      let G := regionIEps uIn a c Λ eps
      let left := G ∩ {p : ℝ × ℝ | p.2 ≤ a}
      let right := G ∩ {p : ℝ × ℝ | a ≤ p.2}
      let L := fun p => Real.log (Ω p)
      let ray := {u : ℝ | (u,a) ∈ G ∧ u < a}
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n))
        (paperLapse n Ωb) (fun p => rb (toUV n p)) (fun p => φb (toUV n p)) →
      IsDoubleNullSolution 2 Λ G Ω r φ →
      HasCenterData G (phiCenterLog (cEps c eps)) Ω r φ →
      (∀ v, (a,v) ∈ G →
        r (a,v) = rb (toUV n (a,v)) ∧
        φ (a,v) = (1-eps)*((c/b0c n)*φb (toUV n (a,v)))) →
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ u, (u,a) ∈ G → u < a →
        ((partialV left)^[k] φ) (u,a) = ((partialV right)^[k] φ) (u,a) ∧
        ((partialV left)^[k] L) (u,a) = ((partialV right)^[k] L) (u,a)) ∧
      (∀ k, 1 ≤ k → k ≤ 4 → ∀ u, (u,a) ∈ G → u < a →
        ((partialV left)^[k] r) (u,a) = ((partialV right)^[k] r) (u,a)) ∧
      (∀ i j, i+j ≤ 3 → ∀ u, (u,a) ∈ G → u < a →
        ((partialU left)^[i] ((partialV left)^[j] r)) (u,a) =
          ((partialU right)^[i] ((partialV right)^[j] r)) (u,a) ∧
        ((partialU left)^[i] ((partialV left)^[j] φ)) (u,a) =
          ((partialU right)^[i] ((partialV right)^[j] φ)) (u,a) ∧
        ((partialU left)^[i] ((partialV left)^[j] L)) (u,a) =
          ((partialU right)^[i] ((partialV right)^[j] L)) (u,a)) ∧
      (∀ k, 1 ≤ k → k ≤ 3 → ∀ u ∈ ray,
        HasDerivWithinAt (fun t => Real.sqrt (r (t,a)) *
          (((partialV right)^[k] φ) (t,a) - ((partialV left)^[k] φ) (t,a))) 0 ray u ∧
        HasDerivWithinAt (fun t => ((partialV right)^[k] L) (t,a) -
          ((partialV left)^[k] L) (t,a)) 0 ray u) ∧
      (∀ u ∈ ray, ∃ dφ dL : ℝ,
        HasDerivWithinAt (fun t => ((partialV left)^[3] φ) (t,a)) dφ ray u ∧
        HasDerivWithinAt (fun t => ((partialV right)^[3] φ) (t,a)) dφ ray u ∧
        HasDerivWithinAt (fun t => ((partialV left)^[3] L) (t,a)) dL ray u ∧
        HasDerivWithinAt (fun t => ((partialV right)^[3] L) (t,a)) dL ray u) ∧
      ContDiffOn ℝ 3 r G ∧ ContDiffOn ℝ 3 φ G ∧ ContDiffOn ℝ 3 L G ∧
      ContinuousOn ((partialV G)^[4] r) G := by
  obtain ⟨_,_,_,_,_,_,U₄,hU₄,e₄,he₄,he₄cap,H₄⟩ := r63b4_source hn hΛ
  obtain ⟨U₀,hU₀,H₀⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  let U := min U₄ (min U₀ (bgSourceCutoff hn hΛ))
  let e := min e₄ (1/16)
  refine ⟨U,lt_min hU₄ (lt_min hU₀.1 (bgSourceCutoff_pos hn hΛ)),
    e,lt_min he₄ (by norm_num),(min_le_left _ _).trans he₄cap,?_⟩
  intro c hc uIn hu eps he V₀ hV₀ Ωb rb φb Ω r φ a G left right L ray hSolB hDataB hSol hData hCone
  have smaller {M : ℝ} (hM : U ≤ M) : uIn ∈ Ico (-M) 0 :=
    ⟨(neg_le_neg hM).trans hu.1,hu.2⟩
  have hu₀ := smaller ((min_le_right _ _).trans (min_le_left _ _))
  have huB := smaller ((min_le_right _ _).trans (min_le_right _ _))
  have hU₄cut : |uIn| ≤ U₄ := by
    rw [abs_of_neg hu.2]
    have h := (smaller (min_le_left _ _)).1
    linarith only [h]
  have he₀ : eps ∈ Ioo (0:ℝ) (min (1/16) (eps1 uIn)) :=
    ⟨he.1,lt_min (he.2.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      (he.2.trans_le (min_le_right _ _))⟩
  have he₄' := he.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  obtain ⟨hi,hwidth,_⟩ := H₀ c hc uIn hu₀ eps he₀
  have ha : a < 0 := uEps_neg he.1
  have hce : cEps c eps ≠ 0 := by
    obtain ⟨hlo,hhi⟩ := rrP_sourceParameterBounds hn hc
    have hshift := rrP_parameterShifts hlo hhi he.1.le (he₀.2.le.trans (min_le_left _ _))
    exact sq_pos_iff.mp (by linarith only [hshift.2.2.2.1])
  have hTop := hwidth a ⟨hi.le,le_rfl⟩
  obtain ⟨S,_,hSG,_,hDataS,hConeS,hRows⟩ := H₄ c hc uIn hu.2 hU₄cut eps he.1 he₄' hi
  clear hRows H₄
  change S.domainEps = G at hSG
  have hReg : IsDoubleNullSolution 3 Λ G S.OmegaEpsSq S.radiusEps S.phiEps :=
    hSG ▸ S.solutionEps
  have hBg := Prio12.rr64A_standingBackgroundNegative hn hΛ huB hV₀ hSolB hDataB
  have hConeEq (v : ℝ) (hv : v ∈ Icc a (vCurveEps c Λ eps a)) :
      r (a,v) = S.radiusEps (a,v) ∧ φ (a,v) = S.phiEps (a,v) := by
    have hp : (a,v) ∈ G := ⟨hi.le,le_rfl,hv.1,hv.2⟩
    have hpb : (a,v) ∈ b0D uIn :=
      ⟨hi.le,hv.1,hv.2.trans_lt (vCurveEps_neg c Λ eps a hΛ hce ha)⟩
    obtain ⟨_,hr,hφ⟩ := hBg _ hpb
    exact ⟨(hCone v hp).1.trans (hr.trans (hConeS v hp).1.symm),
      by rw [(hCone v hp).2,hφ,(hConeS v hp).2]⟩
  have hPos (v : ℝ) (hv : v ∈ Icc a (vCurveEps c Λ eps a)) :
      0 < partialV G S.radiusEps (a,v) := by
    rw [← hSG,S.dRadius_eq hv]
    exact S.dRadius_pos v hv
  have hEqual := prescribedRegionI_eq_of_C2 hΛ ha hi.le hTop hSol
    (LocRi191.gtContU_solution_two hReg) hData hDataS
    (fun v hv => (hConeEq v hv).1) (fun v hv => (hConeEq v hv).2) hPos
  have hΩ : ContDiffOn ℝ 3 Ω G :=
    hReg.2.2.1.congr (fun p hp => (hEqual p hp).1)
  have hφ : ContDiffOn ℝ 3 φ G :=
    hReg.2.2.2.2.1.congr (fun p hp => (hEqual p hp).2.2)
  have hr : ContDiffOn ℝ 4 r G :=
    hReg.2.2.2.1.congr (fun p hp => (hEqual p hp).2.1)
  have hL : ContDiffOn ℝ 3 L G := hΩ.log (fun p hp => (hSol.2.2.2.2.2.1 p hp).ne')
  obtain ⟨hLeft,hRight⟩ := seamC3RI_sideGeometry hi ha hΛ hce hwidth
  have hMatch {f : ℝ × ℝ → ℝ} {k : ℕ} (hf : ContDiffOn ℝ k f G)
      (i j : ℕ) (hij : i+j ≤ k) (u : ℝ) (huG : (u,a) ∈ G) :
      ((partialU left)^[i] ((partialV left)^[j] f)) (u,a) =
        ((partialU right)^[i] ((partialV right)^[j] f)) (u,a) := by
    have hreg : ContDiffOn ℝ (i+j : ℕ) f G := hf.of_le (by exact_mod_cast hij)
    exact (NonColl.mainNoncollapsing_mixedJetRestrict inter_subset_left hLeft hSol.2.1
        i j hreg ⟨huG,show a ≤ a from le_rfl⟩).trans
      (NonColl.mainNoncollapsing_mixedJetRestrict inter_subset_left hRight hSol.2.1
        i j hreg ⟨huG,show a ≤ a from le_rfl⟩).symm
  have hs₃ : IsDoubleNullSolution 3 Λ G Ω r φ :=
    pDoubleNullSystem_iff.mpr ⟨by norm_num,hSol.2.1,hΩ,hr,hφ,hSol.2.2.2.2.2.1,
      (pDoubleNullSystem_iff.mp hSol).2.2.2.2.2.2⟩
  have hsL : IsDoubleNullSolution 3 Λ left Ω r φ :=
    isDoubleNullSolution_mono hs₃ inter_subset_left hLeft
  have hsR : IsDoubleNullSolution 3 Λ right Ω r φ :=
    isDoubleNullSolution_mono hs₃ inter_subset_left hRight
  refine ⟨?_,?_,?_,?_,?_,hr.of_le (by norm_num),hφ,hL,?_⟩
  · intro k _ hk u huG _
    exact ⟨hMatch hφ 0 k (by simpa using hk) u huG, hMatch hL 0 k (by simpa using hk) u huG⟩
  · intro k hk₁ hk₄ u huG _
    have hLr := Ode4.bn08_radius_recursion hsL le_rfl (p := (u,a)) ⟨huG,show a ≤ a from le_rfl⟩
    have hRr := Ode4.bn08_radius_recursion hsR le_rfl (p := (u,a)) ⟨huG,show a ≤ a from le_rfl⟩
    have normal {f : ℝ × ℝ → ℝ} {m : ℕ} (hf : ContDiffOn ℝ m f G)
        (j : ℕ) (hj : j ≤ m) :=
      hMatch hf 0 j (by simpa using hj) u huG
    have hr₁ := normal hr 1 (by norm_num)
    have hr₂ := normal hr 2 (by norm_num)
    have hr₃ := normal hr 3 (by norm_num)
    have hL₁ := normal hL 1 (by norm_num)
    have hL₂ := normal hL 2 (by norm_num)
    have hL₃ := normal hL 3 (by norm_num)
    have hφ₁ := normal hφ 1 (by norm_num)
    have hφ₂ := normal hφ 2 (by norm_num)
    have hφ₃ := normal hφ 3 (by norm_num)
    simp only [Function.iterate_zero_apply,Function.iterate_succ_apply'] at hr₁ hr₂ hr₃ hL₁ hL₂ hL₃ hφ₁ hφ₂ hφ₃
    dsimp only at hLr hRr
    interval_cases k
    · exact hr₁
    · simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
      rw [hLr.1,hRr.1,hL₁,hr₁,hφ₁]
    · simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
      rw [hLr.2.1,hRr.2.1,hL₁,hL₂,hr₁,hr₂,hφ₁,hφ₂]
    · simp only [Function.iterate_succ_apply',Function.iterate_zero_apply]
      rw [hLr.2.2,hRr.2.2,hL₁,hL₂,hL₃,hr₁,hr₂,hr₃,hφ₁,hφ₂,hφ₃]
  · intro i j hij u huG _
    exact ⟨hMatch hr i j (hij.trans (by norm_num)) u huG,
      hMatch hφ i j hij u huG,hMatch hL i j hij u huG⟩
  · intro k _ hk u huRay
    have hz : HasDerivWithinAt (fun _ : ℝ => (0:ℝ)) 0 ray u := hasDerivWithinAt_const u ray 0
    refine ⟨hz.congr_of_mem ?_ huRay,hz.congr_of_mem ?_ huRay⟩
    · intro t ht
      have eφ := hMatch hφ 0 k (by simpa using hk) t ht.1
      simp only [Function.iterate_zero_apply] at eφ
      simp only [eφ,sub_self,mul_zero]
    · intro t ht
      have eL := hMatch hL 0 k (by simpa using hk) t ht.1
      simp only [Function.iterate_zero_apply] at eL
      simp only [eL,sub_self]
  · intro u huRay
    obtain ⟨dφ,dL,hφDeriv,hLDeriv⟩ := seamC3RI_cubicTrace ha hΛ hce hs₃ hData u huRay
    have onSide {A : Set (ℝ × ℝ)} (hA : UniqueDiffOn ℝ A) (hSub : A ⊆ G)
        (hLine : ∀ t ∈ ray, (t,a) ∈ A)
        {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f G) {d : ℝ}
        (h : HasDerivWithinAt (fun t => ((partialV G)^[3] f) (t,a)) d ray u) :
        HasDerivWithinAt (fun t => ((partialV A)^[3] f) (t,a)) d ray u :=
      h.congr_of_mem (fun t ht =>
        NonColl.mainNoncollapsing_iteratedDirectionRestrict hSub hA hSol.2.1
          (0,1) 3 hf (hLine t ht)) huRay
    have hLineL : ∀ t ∈ ray, (t,a) ∈ left := fun _ ht => ⟨ht.1,show a ≤ a from le_rfl⟩
    have hLineR : ∀ t ∈ ray, (t,a) ∈ right := fun _ ht => ⟨ht.1,show a ≤ a from le_rfl⟩
    exact ⟨dφ,dL,onSide hLeft inter_subset_left hLineL hφ hφDeriv,
      onSide hRight inter_subset_left hLineR hφ hφDeriv,
      onSide hLeft inter_subset_left hLineL hL hLDeriv,
      onSide hRight inter_subset_left hLineR hL hLDeriv⟩
  · exact (Calc.contDiffOn_iterate_partialV hSol.2.1 4 0 (by simpa using hr)).continuousOn

end CriticalCollapse.FrontierSeam
