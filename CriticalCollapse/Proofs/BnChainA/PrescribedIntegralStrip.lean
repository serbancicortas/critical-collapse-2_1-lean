module

public import CriticalCollapse.Proofs.BnChainA.PrescribedStripExteriorData
public import CriticalCollapse.Proofs.BnChainA.AttainedStripIntegralChart

@[expose] public section

namespace CriticalCollapse.BnChainA
open Set B0 B0x287 C3xCont212 DoubleNull Elem Eps290 GammaCe Gcc258 Geom LocRi191 NCData RrChainC RrChainD Rrx294
open scoped ContDiff

/-- The attained second strip on the prescribed maximal development supplies
the exterior bootstrap data in the full integral coordinate. The two
integral labels agree on the closed incoming strip, so its width, derivatives
and outgoing characteristic data transfer together (BNASM-CLOSE §2). -/
theorem bnasm_prescribed_strip_in_full_integral {n : ℕ} {Λ eta : ℝ}
    (hn : 4 ≤ n) (hΛ : Λ < 0)
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ))) (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, U ≤ 1 ∧ ∃ epsB > 0, epsB ≤ 1/16 ∧
    ∃ CG ≥ (1 : ℝ), ∃ CN > 0, ∃ Bwidth ≥ (0 : ℝ),
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc (0 : ℝ) 1, ∀ Ω₀ r₀ φ₀ : ℝ × ℝ → ℝ,
      (IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω₀ r₀ φ₀ ∧
        (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω₀) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => r₀ (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φ₀ (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0, r₀ (u,b0VGamma n u)=0 ∧
          hawkingMass Λ (b0P n uIn V₀) Ω₀ r₀ (u,b0VGamma n u)=0 ∧
          φ₀ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
          partialV (b0P n uIn V₀) r₀ (u,b0VGamma n u)/
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2) →
    (∀ p ∈ regionExt uIn V₀,
      kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V₀) r₀ p ∧
      0 < kappaLN n (b0c n) Λ/4*|p.1|^(b0c n^2+2)) →
    let c := b0c n
    HasCurveCData c Λ uIn (regionI c Λ uIn) A (paperLapse n Ω₀) (r₀ ∘ toUV n) (φ₀ ∘ toUV n) →
    ∀ eps : ℝ, 0 < eps → eps ≤ epsB → eps < eps1 uIn →
    let t := uEps eps
    let v := epsilonSeam c Λ eps
    let V := epsilonVSeam n c Λ eps
    let L := b0VGamma n t
    let a := phiCenterLog (cEps c eps)
    ∃ K J O G : ℝ → ℝ, ∃ XL : ℝ → ℝ × ℝ × ℝ,
    let X := K V₀
    ∃ d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
      (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2),
    IsMaximalBackwardDevelopment d ∧
    (∀ V, HasDerivAt K (J V) V ∧ 0 < J V) ∧
    EqOn K (GammaCe.inverseOutgoingChart n) (Icc L (b0VC n Λ t)) ∧
    IsIncrDiffeoOn 4 K (Function.invFunOn K (Icc L V₀)) (Icc L V₀) (Icc t X) ∧
    (∃ η > 0, MixedData 3 Λ uIn t X η a XL d.lapse d.radius d.scalar) ∧
    (∀ V ∈ Icc L V₀,
      d.radius (t,K V) = r₀ (t,V) ∧ d.lapse (t,K V)*J V = G V ∧
      d.scalar (t,K V) = (1-eps)*φ₀ (t,V)) ∧
    (∀ V ∈ Ico L 0,
      G V = 2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V)) ∧
    ContDiffOn ℝ ∞ O (Ico t 0) ∧ (∀ x ∈ Ico t 0, 0 < O x) ∧ O t = 1 ∧
    (∀ x ∈ Ico t 0, HasDerivWithinAt (fun s => Real.log (O s))
      (interiorLapseCoefficient t eps (fun s => r₀ (t,b0Vchart n s))
        (fun s => φ₀ (t,b0Vchart n s)) x) (Ico t 0) x) ∧
    ∃ D : NonCollapsingInteriorData t eps Λ,
    ∃ E : NonCollapsingExteriorData D v V V₀,
    E.domain = b0P n uIn V₀ ∧ E.OmegaSq = Ω₀ ∧ E.radius = r₀ ∧ E.phi = φ₀ ∧
    let I := Icc V V₀
    let Ileft := Icc V 0
    let γ := fun x => Ω₀ (t,x)/derivWithin (fun y => r₀ (t,y)) I x
    let W := fun x => ∫ z in (0 : ℝ)..x, (2*|t|^(c^2)/γ z)^(eps*(2-eps))
    let w := tildeV eps (c^2) |t|
      (fun x => E.OmegaSq (t,x)/partialV E.domain E.radius (t,x))
    let Lw := W V
    let F := Function.invFunOn W I
    let fl := Function.invFunOn w Ileft
    let Ωs := fun p : ℝ × ℝ => d.lapse (p.1,K (fl p.2)) *
      derivWithin K Ileft (fl p.2) * Real.exp (-coneLogJacobian E (c^2) (fl p.2))
    let rs := fun p : ℝ × ℝ => d.radius (p.1,K (fl p.2))
    let φs := fun p : ℝ × ℝ => d.scalar (p.1,K (fl p.2))
    let Q := strip2 uIn t Lw
    let q := c^2
    V < 0 ∧ Lw < 0 ∧ W 0 = 0 ∧ 0 < W V₀ ∧
    IsIncrDiffeoOn 4 W F I (Icc Lw (W V₀)) ∧
    IsIncrDiffeoOn 4 w fl Ileft (Icc Lw 0) ∧
    EqOn w W Ileft ∧ EqOn fl F (Icc Lw 0) ∧
    strip2 uIn t V ⊆ (fun p : ℝ × ℝ => (p.1,K p.2)) ⁻¹' d.domain ∧
    IsDoubleNullSolution 3 Λ Q Ωs rs φs ∧
    (∀ z ∈ Icc Lw 0,
      φs (t,z) = (1-eps)*φ₀ (t,F z) ∧
      Real.log (Ωs (t,z)) = -eps*q*(2-eps)*Real.log |t|+Real.log (Ω₀ (t,F z)) ∧
      rs (t,z) = r₀ (t,F z)) ∧
    (      ∀ p ∈ Q,
        let U := |p.1|
        let w := |p.2|
        let H := U^(q+2)+w^(2*(n : ℝ)-1)
        CG⁻¹*H ≤ partialV Q (rs) p ∧ partialV Q (rs) p ≤ CG*H ∧
        CG⁻¹*(U^q/H) ≤ Gt36.bondiGamma Q (Ωs) (rs) p ∧
        Gt36.bondiGamma Q (Ωs) (rs) p ≤ CG*(U^q/H) ∧
        CG⁻¹*U^q ≤ (Ωs) p ∧ (Ωs) p ≤ CG*U^q ∧
        |partialV Q (φs) p| ≤ CG*(U^(q+1)+w^((n : ℝ)-1)*U^(-1/2 : ℝ)) ∧
        |partialV Q (fun p => Real.log ((Ωs) p)) p| ≤
          CG*(U^(q+1)+w^((n : ℝ)-1-(n : ℝ)/(q+2))) ∧
        |((partialV Q)^[2] (rs)) p| ≤
          CG*(U^(2*q+3)+U^(q+2)*w^((n : ℝ)-1-(n : ℝ)/(q+2))+w^(2*(n : ℝ)-2)) ∧
        |((partialV Q)^[2] (φs)) p| ≤ CG*(U^(2*q+2)+w^((n : ℝ)-2)*U^(-1/2 : ℝ)) ∧
        |((partialV Q)^[2] (fun p => Real.log ((Ωs) p))) p| ≤
          CG*(U^(2*q+2)+w^((n : ℝ)-2-(n : ℝ)/(q+2))) ∧
        |((partialV Q)^[3] (rs)) p| ≤
          CG*(U^(3*q+4)+U^(q+2)*w^((n : ℝ)-2-(n : ℝ)/(q+2))+w^(2*(n : ℝ)-3)) ∧
        |((partialV Q)^[3] (φs)) p| ≤
          CG*(U^(3*q+3)+w^((n : ℝ)-3)*U^(-1/2 : ℝ)+
            w^((n : ℝ)-2-(n : ℝ)/(q+2))*U^(q+1)) ∧
        |partialU Q (φs) p| ≤ CG*U^(-1 : ℝ)) ∧
    |Lw| ≤ 1 ∧ |Lw|^(2*(n : ℝ)-1+1) ≤ Bwidth*|t|^(q+2) ∧
    ∀ u ∈ Icc uIn t,
      |rs (u,Lw)-|u|/2| ≤ CN*|u|^(q+2) ∧
      |partialU Q rs (u,Lw)+1/2| ≤ CN*|u|^2 := by
  obtain ⟨U,hU,hU1,epsB,hB,hB16,CG,hCG,_,_,_,_,CN,hCN,Bwidth,hW,hSource⟩ :=
    strip2GJ_prescribedSource_with_exterior_size_data hn hΛ heta heta1 A hA
  refine ⟨U,hU,hU1,epsB,hB,hB16,CG,hCG,CN,hCN,Bwidth,hW,?_⟩
  intro uIn huIn V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt c hAdata eps he heB he1 t v V L a
  obtain ⟨K,J,O,G,XL,d,hMax,hJ,hK,hChart,hData,hTrace,hNeg,hO,hOpos,hO0,hORay,
    D,E,hEDom,hEO,hER,hEF,hCover,hSol,hTop,hRows,_,_,hUnit,hWidth,hIncoming⟩ :=
    hSource uIn huIn V₀ hV₀ Ω₀ r₀ φ₀ hBG hExt hAdata eps he heB he1
  have heLt : eps < 1 := heB.trans_lt (hB16.trans_lt (by norm_num))
  have hd : cEps c eps ≠ 0 :=
    (mul_pos (sub_pos.mpr heLt) (b0Par_c_pos n hn)).ne'
  have hV : V < 0 := b0Vchart_neg
    (vCurveEps_neg c Λ eps t hΛ hd (uEps_neg he))
  subst Ω₀
  subst r₀
  have h := bnasm_attained_strip_integral_identification (n := n) hV hV₀.1 E
  obtain ⟨hLo,hZero,hHi,hFull,hLeft,hEq,hInv⟩ := h
  have hw := hEq (show V ∈ Icc V 0 from ⟨le_rfl,hV.le⟩)
  dsimp only at hw
  refine ⟨K,J,O,G,XL,d,hMax,hJ,hK,hChart,hData,hTrace,hNeg,hO,hOpos,hO0,hORay,
    D,E,hEDom,rfl,rfl,hEF,hV,hLo,hZero,hHi,hFull,hLeft,hEq,hInv,hCover,?_⟩
  dsimp only
  rw [← hw]
  refine ⟨hSol,?_,?_,hUnit,hWidth,hIncoming⟩
  · intro z hz
    have hlabel := hInv (x := z) (by dsimp only; rw [← hw]; exact hz)
    have htrace := hTop z hz
    rw [← hlabel]
    exact htrace
  · intro p hp
    simpa only [Gt36.bondiGamma, Function.iterate_succ_apply', Function.iterate_zero,
      id_eq, Function.comp_def] using hRows.2.2.2 p hp

end CriticalCollapse.BnChainA
