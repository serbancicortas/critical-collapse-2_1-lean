module

public import CriticalCollapse.Proofs.RrChainA.SignedRegionILapseSource
public import CriticalCollapse.Proofs.RiEps.PrescribedBackgroundRestriction

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull Elem GammaCe NCData Ri211 RiEps RrChainA Rrx294

set_option autoImplicit false

/-- The signed RR-F1-L1 lapse rows on an arbitrary development with the
prescribed background and perturbed centre data. The constants and
cutoffs are the choices in the landed RR-F1-L1 statement. -/
theorem rrF1RI_signedLapseOnPrescribedFields {n : ℕ} {Λ : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0) :
    let L1 := rrF1L1_source hn hΛ
    let M := L1.choose
    ∀ c : ℝ, c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) →
    ∀ uIn < 0, |uIn| ≤ L1.choose_spec.2.choose →
    ∀ eps : ℝ, 0 < eps → eps < L1.choose_spec.2.choose_spec.2.choose → uIn < uEps eps →
    let a := uEps eps
    let z := epsilonSeam c Λ eps
    let G := regionIEps uIn a c Λ eps
    let ce := cEps c eps
    ∀ D : NonCollapsingSolutionData a z eps Λ,
    D.domain = regionK (c^2) (curveCoeffEps c Λ 0) uIn → D.domainEps = G →
    HasCenterData D.domain (phiCenterLog c) D.OmegaSq D.radius D.phi →
    HasCenterData G (phiCenterLog ce) D.OmegaEpsSq D.radiusEps D.phiEps →
      let r := D.radiusEps
      let L := Rij276.logLapseError D.OmegaEpsSq ce
      let H := fun v => eps*(2-eps)*Real.log (2*partialV D.domain D.radius (a,v))
      let h₁ := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))
      let h₂ := fun v => eps*(2-eps)*
        (partialV D.domain (partialV D.domain (partialV D.domain D.radius)) (a,v)/
          partialV D.domain D.radius (a,v)-
          (partialV D.domain (partialV D.domain D.radius) (a,v)/partialV D.domain D.radius (a,v))^2)
      let I := Icc a z
      let h₃ := derivWithin h₂ I
      let active := fun (h : ℝ → ℝ) v => if a < v then h v else 0
      (∀ v ∈ I, 0 ≤ H v ∧ H v ≤ M*eps*|a|^(2-c^2*(c^2+1))) ∧
      ∀ p ∈ G,
        let u := |p.1|
        let v := |p.2|
        let X := u/v
        let F := eps*|a|^(2-c^2*(c^2+1))
        let B₁ := u^((1-ce^2)*(3+2*ce^2)/2)*Real.sqrt X
        let B₁' := r p*(u^(ce^2+1/2)*v^(-ce^2-1/2))
        let B₀ := r p*(u^(2*ce^2+1/2)*v^(-2*ce^2+1/2))
        |partialV G L p-active h₁ p.2| ≤ M*B₁ ∧
        |partialV G L p-active h₁ p.2| ≤ M*B₁' ∧
        |partialV G (partialV G L) p+Λ/2-active h₂ p.2| ≤ M*X^(ce^2+1) ∧
        |partialV G (partialV G (partialV G L)) p-active h₃ p.2| ≤ M*u^(ce^2+1)*v^(-ce^2-2) ∧
        |GarfExact.lapse ce p*(Real.exp (L p-active H p.2)-1)| ≤ M*B₀ ∧
        |active h₁ p.2| ≤ M*F*v⁻¹ ∧ |active h₂ p.2| ≤ M*F*v^(-2 : ℝ) := by
  intro L1 M c hc uIn hu hU eps he heCut hi a z G ce D hDB hDG hdD hdE r L H h₁ h₂ I h₃ active
  have cap := L1.choose_spec.2.choose_spec.2.choose_spec.2.1
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have he16 : eps ≤ 1/16 := (heCut.le.trans cap).trans
    ((div_le_iff₀ (by positivity : 0 < 200*(n : ℝ)^2)).2
      (by nlinarith only [hnR, sq_nonneg ((n : ℝ)-4)]))
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn hc
  have hShift := rrP_parameterShifts hc₀ hc₁ he.le he16
  have hce : ce ≠ 0 := sq_pos_iff.mp (by linarith only [hShift.2.2.2.1])
  have ha := uEps_neg he
  obtain ⟨S,hSB,hSG,hdS,hdSE,_,hRows⟩ :=
    L1.choose_spec.2.choose_spec.2.choose_spec.2.2.1 c hc uIn hu hU eps he heCut hi
  have hK : 0 < curveCoeffEps c Λ 0 := rrP_curveCoefficient_pos hΛ
  have hEq := prescribedRegionI_eq_of_backgroundRestriction hΛ hK hK ha hi.le D.hab
    D S hDB hSB hDG hSG hdD hdS (hDG.symm ▸ hdE) (hSG.symm ▸ hdSE)
  have hL : EqOn L (Rij276.logLapseError S.OmegaEpsSq ce) G :=
    fun p hp => congrArg (fun x => Real.log x-Real.log (GarfExact.lapse ce p)) (hEq p hp).1
  have hLV : EqOn (partialV G L) (partialV G (Rij276.logLapseError S.OmegaEpsSq ce)) G :=
    fun _ hp => partialV_congr hL hp
  have hLVV : EqOn (partialV G (partialV G L))
      (partialV G (partialV G (Rij276.logLapseError S.OmegaEpsSq ce))) G :=
    fun _ hp => partialV_congr hLV hp
  have hCone (v : ℝ) (hv : v ∈ I) : (a,v) ∈ G := ⟨hi.le,le_rfl,hv.1,hv.2⟩
  have hJets := r63b4_backgroundConeRadiusJets_congr D S
    (fun v hv => (hEq (a,v) (hCone v hv)).2.1)
  let HS := fun v => eps*(2-eps)*Real.log (2*partialV S.domain S.radius (a,v))
  let h₁S := fun v => eps*(2-eps)*
    (partialV S.domain (partialV S.domain S.radius) (a,v)/partialV S.domain S.radius (a,v))
  let h₂S := fun v => eps*(2-eps)*
    (partialV S.domain (partialV S.domain (partialV S.domain S.radius)) (a,v)/
      partialV S.domain S.radius (a,v)-
      (partialV S.domain (partialV S.domain S.radius) (a,v)/partialV S.domain S.radius (a,v))^2)
  have hHEq : EqOn H HS I := by
    intro v hv
    dsimp [H, HS]
    rw [(hJets v hv).1]
  have h₁Eq : EqOn h₁ h₁S I := by
    intro v hv
    obtain ⟨j₁,j₂,_⟩ := hJets v hv
    dsimp [h₁, h₁S]
    rw [j₁,j₂]
  have h₂Eq : EqOn h₂ h₂S I := by
    intro v hv
    obtain ⟨j₁,j₂,j₃⟩ := hJets v hv
    dsimp [h₂, h₂S]
    rw [j₁,j₂,j₃]
  have h₃Eq : EqOn h₃ (derivWithin h₂S I) I := fun _ hv => derivWithin_congr h₂Eq (h₂Eq hv)
  refine ⟨?_, ?_⟩
  · intro v hv
    obtain ⟨_, hA, hpos, hbound⟩ := hRows.1 v hv
    change _ = HS v at hA
    rw [hHEq hv, ← hA]
    exact ⟨hpos, hbound⟩
  intro p hp u v X F B₁ B₁' B₀
  have activate {f g : ℝ → ℝ} (hfg : EqOn f g I) : active f p.2 = active g p.2 := by
    by_cases ht : a < p.2
    · simpa only [active,ite_eq_left ht] using
        hfg (rrP_outgoingTransportSegment hΛ hce ha hp ht.le).1
    · simp only [active, ite_eq_right ht]
  have hv : 0 < v := abs_pos.mpr
    (hp.2.2.2.trans_lt (vCurveEps_neg c Λ eps p.1 hΛ hce (hp.2.1.trans_lt ha))).ne
  obtain ⟨b₁,b₁',b₂,b₃,_,_,_,_,b₀,_,bh₁,bh₂⟩ := hRows.2 p hp
  obtain ⟨_,hr,_⟩ := hEq p hp
  have activeAbs (f : ℝ → ℝ) : |active f p.2| = (if a < p.2 then |f p.2| else 0) := by
    by_cases ht : a < p.2 <;> simp [active, ht]
  have h1abs : |active h₁S p.2| * v ≤ M*F := by
    change (if a < p.2 then |h₁S p.2| else 0) * v ≤ M*eps*|a|^(2-c^2*(c^2+1)) at bh₁
    rw [activeAbs]
    simpa only [F, mul_assoc] using bh₁
  have h2abs : |active h₂S p.2| * v^2 ≤ M*F := by
    change (if a < p.2 then |h₂S p.2| else 0) * v^2 ≤ M*eps*|a|^(2-c^2*(c^2+1)) at bh₂
    rw [activeAbs]
    simpa only [F, mul_assoc] using bh₂
  rw [hL hp, hLV hp, hLVV hp, partialV_congr hLVV hp,
    activate hHEq, activate h₁Eq, activate h₂Eq, activate h₃Eq]
  refine ⟨b₁, ?_, b₂, ?_, ?_, ?_, ?_⟩
  · simpa only [B₁', r, hr] using b₁'
  · rw [mul_assoc]
    exact b₃
  · simpa only [B₀, r, hr] using b₀
  · exact (le_mul_inv_iff₀ hv).2 h1abs
  · rw [Real.rpow_neg hv.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact (le_mul_inv_iff₀ (pow_pos hv 2)).2 h2abs

end CriticalCollapse.Cond
