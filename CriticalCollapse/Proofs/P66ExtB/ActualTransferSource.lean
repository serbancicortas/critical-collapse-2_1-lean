module

public import CriticalCollapse.Proofs.P66ExtB.PrescribedWithConstructedJacobian
public import CriticalCollapse.Proofs.P66ExtB.TransferLapse
public import CriticalCollapse.Proofs.BnChainA.LandedConeData
public import CriticalCollapse.Proofs.EpsChainA.BackgroundData

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set B0 B0x287 Elem NCData EpsChainA BnChainA
open scoped ContDiff

/-- Graph node P66-TRANS (P66-BOOTSTRAP L406–420; TeX L2302–2331 and
L2686–2692). For each source background, retain the full original-chart
regularity, center data, exterior size rows and seam jets. Construct the
actual characteristic data and transfer every row on the positive strip. -/
theorem p66Trans_from_source_background
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) {CE : ℝ} (hCE : 1 ≤ CE) :
    let κ := kappaLN n (b0c n) Λ
    ∃ U_E > 0,
    let q := b0c n^2
    let A := max (max CE (4/κ)) 1
    let κJ := 128*A^2
    let K := 38*κJ^3*A^4
    ∀ (a V₀ ε₁ : ℝ), a < 0 → |a| ≤ U_E → 0 < V₀ → V₀ ≤ 1 → 0 < ε₁ →
    ∀ (Ω r φ : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ ∧
       (∀ k : ℕ,
         ContDiffOn ℝ k (paperLapse n Ω) (b0D a) ∧
         ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D a) ∧
         ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D a)) ∧
       ∀ u ∈ Ico a 0,
         r (u,b0VGamma n u) = 0 ∧
         hawkingMass Λ (b0P n a V₀) Ω r (u,b0VGamma n u) = 0 ∧
         φ (u,b0VGamma n u) = -b0c n*Real.log (-u) ∧
         partialV (b0P n a V₀) r (u,b0VGamma n u) /
           (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) →
    let vneg := fun ε => b0Vchart n (vCurveEps (b0c n) Λ ε (uEps ε))
    let I := Ico a (0 : ℝ)
    let D := I ×ˢ Icc 0 V₀
    let Sminus := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
    IsDoubleNullSolution 3 Λ D Ω r φ →
    IsDoubleNullSolution 3 Λ Sminus Ω r φ →
    (∀ ε ∈ Ioo 0 ε₁, vneg ε < 0 ∧ Icc a (uEps ε) ×ˢ Icc (vneg ε) 0 ⊆ Sminus) →
    (∀ p ∈ Sminus, 0 < partialV Sminus r p) →
    (∀ a₁ ∈ I,
      let Q := Ico a₁ (0 : ℝ) ×ˢ Icc 0 V₀
      ∀ p ∈ Q,
      CE⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ CE*|Real.log (-p.1)| ∧
      CE⁻¹*|p.1|^(-1 : ℝ) ≤ |partialU Q φ p| ∧
      |partialU Q φ p| ≤ CE*|p.1|^(-1 : ℝ) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV Q)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |partialU Q ((partialV Q)^[j] φ) p| ≤ CE*|p.1|^((j : ℝ)*(q+1)-1)) ∧
      |r p+p.1/2| ≤ CE*|p.1|^(q+2) ∧
      |partialU Q r p+1/2| ≤ CE*|p.1|^(q+1) ∧
      |partialV Q r p-κ/2*|p.1|^(q+2)| ≤ CE*|p.1|^(q+2)*|p.1|^(2-b0alpha n) ∧
      (∀ i ≤ 4, |((partialV Q)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1)+1)) ∧
      (∀ i ≤ 4, |partialU Q ((partialV Q)^[i] r) p| ≤ CE*|p.1|^((i : ℝ)*(q+1))) ∧
      CE⁻¹*|p.1|^q ≤ Ω p ∧ Ω p ≤ CE*|p.1|^q ∧
      |partialU Q Ω p| ≤ CE*|p.1|^(q-1) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV Q)^[j] (fun p => Real.log (Ω p))) p| ≤ CE*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |partialU Q ((partialV Q)^[j] (fun p => Real.log (Ω p))) p| ≤
          CE*|p.1|^((j : ℝ)*(q+1)-1))) →
    (∀ u ∈ I,
      Ω (u,0) = Ω (u,0) ∧ r (u,0) = r (u,0) ∧ φ (u,0) = φ (u,0) ∧
      (∀ j ≤ 3, ((partialV D)^[j] φ) (u,0) = ((partialV Sminus)^[j] φ) (u,0)) ∧
      (∀ j ≤ 3, ((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0) =
        ((partialV Sminus)^[j] (fun p => Real.log (Ω p))) (u,0)) ∧
      (∀ j ≤ 4, ((partialV D)^[j] r) (u,0) = ((partialV Sminus)^[j] r) (u,0))) →
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
    let oldS := Icc (vneg ε) V₀
    let γ := fun v => Ω (Elem.uEps ε,v)/derivWithin (fun v => r (Elem.uEps ε,v)) oldS v
    let F := fun v => ∫ t in (0 : ℝ)..v, (2*|Elem.uEps ε|^q/γ t)^(ε*(2-ε))
    let W := F V₀
    let V := Function.invFunOn F oldS
    let b := Elem.uEps ε
    let β := q+1
    let L := b0VGamma n b
    let VC := b0VC n Λ b
    let rIn := fun v => r (b,b0Vchart n v)
    let phiIn := fun v => φ (b,b0Vchart n v)
    let rBar := fun v => r (b,v)
    let phiBar := fun v => φ (b,v)
    b < 0 ∧ |b|^(-2*ε) = 4 ∧
    ∃ O OB R PhiEps G psi : ℝ → ℝ,
      ContDiffOn ℝ ∞ O (Ico b 0) ∧
      (∀ v ∈ Ico b 0, 0 < O v) ∧ O b = 1 ∧
      (∀ v ∈ Ico b 0, HasDerivWithinAt (fun t => Real.log (O t))
        (Eps290.interiorLapseCoefficient b ε rIn phiIn v) (Ico b 0) v) ∧
      (∀ other : ℝ → ℝ, (∀ v ∈ Ico b 0, 0 < other v) → other b = 1 →
        (∀ v ∈ Ico b 0, HasDerivWithinAt (fun t => Real.log (other t))
          (Eps290.interiorLapseCoefficient b ε rIn phiIn v) (Ico b 0) v) →
        EqOn other O (Ico b 0)) ∧
      ContDiffOn ℝ 3 OB (Icc VC V₀) ∧
      (∀ V ∈ Icc VC V₀, 0 < OB V) ∧
      OB VC = 2*(n : ℝ)*|VC|^((2*n-1 : ℕ) : ℝ)*O (GammaCe.inverseOutgoingChart n VC) ∧
      (∀ V ∈ Icc VC V₀, HasDerivWithinAt (fun t => Real.log (OB t))
        (Eps290.exteriorLapseCoefficient VC V₀ ε rBar phiBar V) (Icc VC V₀) V) ∧
      (∀ other : ℝ → ℝ, (∀ V ∈ Icc VC V₀, 0 < other V) →
        other VC = 2*(n : ℝ)*|VC|^((2*n-1 : ℕ) : ℝ)*O (GammaCe.inverseOutgoingChart n VC) →
        (∀ V ∈ Icc VC V₀, HasDerivWithinAt (fun t => Real.log (other t))
          (Eps290.exteriorLapseCoefficient VC V₀ ε rBar phiBar V) (Icc VC V₀) V) →
        EqOn other OB (Icc VC V₀)) ∧
      (∀ V ∈ Ico VC 0, OB V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*
        O (GammaCe.inverseOutgoingChart n V)) ∧
      ContDiffOn ℝ 4 R (Icc L V₀) ∧ ContDiffOn ℝ 3 PhiEps (Icc L V₀) ∧
      ContDiffOn ℝ 3 G (Icc L V₀) ∧
      (∀ V ∈ Icc L V₀, 0 < derivWithin R (Icc L V₀) V) ∧
      (∀ V ∈ Icc L V₀, 0 < G V) ∧ R L = 0 ∧
      (∀ V ∈ Ico L 0, R V = rIn (GammaCe.inverseOutgoingChart n V) ∧
        PhiEps V = (1-ε)*phiIn (GammaCe.inverseOutgoingChart n V) ∧
        G V = 2*(n : ℝ)*|V|^((2*n-1 : ℕ) : ℝ)*O (GammaCe.inverseOutgoingChart n V)) ∧
      (∀ V ∈ Icc VC V₀, R V = rBar V ∧ PhiEps V = (1-ε)*phiBar V ∧ G V = OB V) ∧
      0 < R V₀ ∧ ContDiffOn ℝ 3 psi (Icc 0 (R V₀)) ∧
      (∀ V ∈ Icc L V₀, psi (R V) = PhiEps V) ∧
      (∀ other : ℝ → ℝ, (∀ V ∈ Icc L V₀, other (R V) = PhiEps V) →
        EqOn other psi (Icc 0 (R V₀))) ∧
      (∀ (Lambda : ℝ) (D : Set (ℝ × ℝ)) (OD RD PD : ℝ × ℝ → ℝ),
        IsMaximalDevelopment 2 Lambda (R V₀) psi D OD RD PD →
        IsDevelopment 2 Lambda (R V₀) psi D OD RD PD ∧
        ∀ V ∈ Icc L V₀, (0,2*R V) ∈ D ∧
          RD (0,2*R V) = R V ∧ PD (0,2*R V) = PhiEps V) ∧
      let T := Icc (F (vneg ε)) W
      let φL := fun w => PhiEps (V w)
      let ωL := fun w => Real.log (G (V w) * derivWithin V T w)
      let rL := fun w => R (V w)
    let CL := 5*K^3*CE
    let ψ := exteriorPsi φL (fun j => iteratedDerivWithin j φL (Icc 0 W) 0)
    ContDiffOn ℝ 3 φL (Icc 0 W) ∧ ContDiffOn ℝ 3 ωL (Icc 0 W) ∧
    ContDiffOn ℝ 4 rL (Icc 0 W) ∧
    ∀ w ∈ Icc 0 W,
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j φL (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*β)) ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j ωL (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*β)) ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j rL (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*β+1)) ∧
      (κ/4)/κJ*|b|^(β+1) ≤ derivWithin rL (Icc 0 W) w ∧
      derivWithin rL (Icc 0 W) w ≤ κJ*CE*|b|^(β+1) ∧
      iteratedDerivWithin 2 rL (Icc 0 W) w =
        derivWithin ωL (Icc 0 W) w*derivWithin rL (Icc 0 W) w-
          rL w*(derivWithin φL (Icc 0 W) w)^2 ∧
      (|ψ w| ≤ CL*w^3*|b|^(3*β) ∧
        |derivWithin ψ (Icc 0 W) w| ≤ CL*w^2*|b|^(3*β) ∧
        |iteratedDerivWithin 2 ψ (Icc 0 W) w| ≤ CL*w*|b|^(3*β)) ∧
      (∀ j ≤ 1,
        |iteratedDerivWithin j ωL (Icc 0 W) w-iteratedDerivWithin j ωL (Icc 0 W) 0| ≤
          CL*w*|b|^(((j : ℝ)+1)*β)) ∧
      (∀ i ≤ 1,
        |iteratedDerivWithin (i+1) rL (Icc 0 W) w-iteratedDerivWithin (i+1) rL (Icc 0 W) 0| ≤
          CL*w*|b|^(((i : ℝ)+2)*β+1)) := by
  intro κ
  have hκ : 0 < κ := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  have hq := sq_nonneg (b0c n)
  have hq1 := (b0Par_c_sq_mem n hn).1.2.le
  have hα := (b0Par_two_sub_alpha n hn).2.1
  obtain ⟨UX,hUX,hTransfer⟩ := p66Trans_prescribed_with_constructed_jacobian hCE hκ hq hq1 hα
  obtain ⟨UD,hUD,hD⟩ := nonCollapsingDataOnUEpsilonDefinition_of_fullBackground n hn Λ hΛ
  obtain ⟨UG,hUG,_,hG⟩ := nonCollapsingData_canonicalCone n hn Λ hΛ
  let UPos := min (1/2 : ℝ) ((κ/(4*CE))^(1/(2-b0alpha n)))
  have hUPos : 0 < UPos := lt_min (by norm_num)
    (Real.rpow_pos_of_pos (div_pos hκ (mul_pos (by norm_num) (by linarith))) _)
  let U := min UX (min UPos (min UD UG/2))
  refine ⟨U,lt_min hUX.1 (lt_min hUPos (half_pos (lt_min hUD hUG))),?_⟩
  intro q A κJ K a V₀ ε₁ ha haU hV₀ hV₀E hε₁ Ω r φ hSol vneg I D Sminus
    hsP hsN hDomain hSlope hRows hJets
  have hlocal := haU.trans (min_le_left UX (min UPos (min UD UG / 2)))
  have hdata := haU.trans (min_le_right UX (min UPos (min UD UG / 2)))
  have hhalf := hdata.trans (min_le_right UPos (min UD UG / 2))
  have haD : a ∈ Ioo (-UD) 0 := by
    rw [abs_of_neg ha] at hhalf
    exact ⟨by linarith [min_le_left UD UG],ha⟩
  have haG : a ∈ Ioo (-UG) 0 := by
    rw [abs_of_neg ha] at hhalf
    exact ⟨by linarith [min_le_right UD UG],ha⟩
  have hVN : V₀ ∈ Ioc (0 : ℝ) 1 := ⟨hV₀,hV₀E⟩
  obtain ⟨cap,hcap,hData⟩ := hD a haD V₀ hVN
  obtain ⟨geo,hgeo,hGeo⟩ := hG a haG V₀ hVN
  have hExtDom : regionExt a V₀ = Ico a 0 ×ˢ Icc 0 V₀ := by
    ext p
    simp only [regionExt,mem_ofPred_eq,mem_prod,mem_Ico,mem_Icc]
    tauto
  have hExt : ∀ p ∈ regionExt a V₀,
      κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt a V₀) r p ∧
      0 < κ/4*|p.1|^(b0c n^2+2) := by
    rw [hExtDom]
    exact exteriorPositivity_from_source_rows (by linarith : 0 < CE) hκ hα a V₀ r φ Ω hRows
        a ⟨le_rfl,ha⟩ (hdata.trans (min_le_left _ _))
  obtain ⟨dJ,hdJ,hJac⟩ :=
    p66Jac_from_background_rows hCE hκ hq hq1 hα a V₀ ε₁ Λ ha hV₀ hε₁
      Ω r φ vneg Sminus hsP hsN hDomain hSlope hRows hJets
  obtain ⟨dT,hdT,hRowsTrans⟩ := hTransfer a V₀ ε₁ Λ ha
    hlocal hV₀ hε₁ Ω r φ vneg Sminus hsP hsN hDomain hSlope hRows hJets
  refine ⟨min (min dJ dT) (min cap geo),
    lt_min (lt_min hdJ hdT) (lt_min hcap hgeo),?_⟩
  intro ε hε oldS γ F W V b β L VC rIn phiIn rBar phiBar
  have heJ : ε ∈ Ioo 0 dJ :=
    ⟨hε.1,(hε.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)⟩
  have heT : ε ∈ Ioo 0 dT :=
    ⟨hε.1,(hε.2.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)⟩
  have heD : ε ∈ Ioo 0 cap :=
    ⟨hε.1,(hε.2.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)⟩
  have heG : ε ∈ Ioo 0 geo :=
    ⟨hε.1,(hε.2.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)⟩
  obtain ⟨hb,he₁,hF0,_,hImage,_,hV,_,hRight,hMap,hWidth,_,hOldR,_,_⟩ := hJac ε heJ
  have hneg := (hDomain ε ⟨hε.1,he₁⟩).1
  have hA : 0 < A := zero_lt_one.trans_le (le_max_right _ _)
  have hκJ : 0 < κJ := mul_pos (by norm_num) (pow_pos hA _)
  have hW : 0 < W := (mul_pos (inv_pos.mpr hκJ) hV₀).trans_le hWidth
  let T := Icc (F (vneg ε)) W
  let P := Icc 0 W
  have hPT : P ⊆ T := by
    have hz := mem_image_of_mem F (show 0 ∈ oldS from ⟨hneg.le,hV₀.le⟩)
    change F '' oldS = T at hImage
    change F 0 = 0 at hF0
    rw [hImage,hF0] at hz
    exact Icc_subset_Icc hz.1 le_rfl
  have hgeoε := hGeo ε heG
  have hVC : VC < 0 := hgeoε.2.2.2.2.2.2.2.1
  have hstart : b < GammaCe.inverseOutgoingChart n VC := hgeoε.2.2.2.2.2.2.2.2.1
  have hMono := B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ ha hV₀ hSol
  obtain ⟨_,_,_,_,_,drB,_,_,_⟩ :=
    nonCollapsingData_backgroundTraces_of_fullInputs hn hΛ ha hV₀ hSol hExt hb hVC hstart
  obtain ⟨hbneg,hbScale,O,OB,R,PhiEps,G,psi,hO,hOp,hO0,hOd,hOu,hOB,hOBp,hOB0,hOBd,hOBu,
    hover,hR,hPhi,hG,hRp,hGp,hR0,hMinus,hPlus,hOuter,hPsi,hTrace,hUnique,hDevelop⟩ :=
    hData κ Ω r φ hSol hExt ε heD
  obtain ⟨_,_,hScale⟩ := bn02_background_cone_formulas hn ha hV₀ hε.1 hb hVC hstart hSol
    hMono hOp hO0 hOd hOBp hOB0 hOBd drB
  have hOnExt (w : ℝ) (hw : w ∈ P) := hPlus (V w)
    ⟨hVC.le.trans (hMap hw).1,(hMap hw).2⟩
  have hΩPos : ∀ v ∈ Icc (0 : ℝ) V₀, 0 < Ω (b,v) :=
    fun _ hv => hsP.2.2.2.2.2.1 _ ⟨hb,hv⟩
  have hrPos : ∀ v ∈ Icc (0 : ℝ) V₀, 0 < partialV (regionExt a V₀) r (b,v) := by
    intro v hv
    obtain ⟨hbound,hpos⟩ := hExt (b,v) ⟨hb.1,hb.2,hv.1,hv.2⟩
    exact hpos.trans_le hbound
  have eφ : EqOn (fun w => PhiEps (V w)) (fun w => (1-ε)*φ (b,V w)) P :=
    fun w hw => (hOnExt w hw).2.1
  have er : EqOn (fun w => R (V w)) (fun w => r (b,V w)) P :=
    fun w hw => (hOnExt w hw).1
  have eω : EqOn (fun w => Real.log (G (V w)*derivWithin V T w))
      (fun w => -ε*q*(2-ε)*Real.log |b|+Real.log (Ω (b,V w))) P := by
    have h := p66Trans_lapse_on_positive_chart (n := n) hV₀ hneg.le hε.1
      (hExtDom.symm ▸ hsP.2.2.1) (hExtDom.symm ▸ hsP.2.2.2.1) hb hΩPos hrPos (hOldR.differentiableOn (by norm_num))
      hScale hW hPT hV hMap hRight
    intro w hw
    change Real.log (G (V w)*derivWithin V T w) = _
    rw [show G (V w) = OB (V w) from (hOnExt w hw).2.2]
    exact h hw
  refine ⟨hbneg,hbScale,O,OB,R,PhiEps,G,psi,hO,hOp,hO0,hOd,hOu,hOB,hOBp,hOB0,hOBd,hOBu,
    hover,hR,hPhi,hG,hRp,hGp,hR0,hMinus,hPlus,hOuter,hPsi,hTrace,hUnique,hDevelop,?_⟩
  obtain ⟨cφ,cω,cr,est⟩ := hRowsTrans ε heT
  refine ⟨cφ.congr eφ,cω.congr eω,cr.congr er,?_⟩
  intro w hw
  have hz : 0 ∈ P := ⟨le_rfl,hW.le⟩
  have eψ : EqOn
      (exteriorPsi (fun w => PhiEps (V w))
        (fun j => iteratedDerivWithin j (fun w => PhiEps (V w)) P 0))
      (exteriorPsi (fun w => (1-ε)*φ (b,V w))
        (fun j => iteratedDerivWithin j (fun w => (1-ε)*φ (b,V w)) P 0)) P := by
    intro x hx
    unfold exteriorPsi
    rw [eφ hx]
    simp only [iteratedDerivWithin_congr eφ hz]
  obtain ⟨f,l,g,s₁,s₂,ray,taylor,dl,dr⟩ := est w hw
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    rw [iteratedDerivWithin_congr eφ hw]; exact f j hj
  · intro j hj
    rw [iteratedDerivWithin_congr eω hw]; exact l j hj
  · intro j hj
    rw [iteratedDerivWithin_congr er hw]; exact g j hj
  · rw [derivWithin_congr er (er hw)]; exact s₁
  · rw [derivWithin_congr er (er hw)]; exact s₂
  · rw [iteratedDerivWithin_congr er hw,derivWithin_congr eω (eω hw),
      derivWithin_congr er (er hw),er hw,derivWithin_congr eφ (eφ hw)]
    exact ray
  · rw [eψ hw,derivWithin_congr eψ (eψ hw),iteratedDerivWithin_congr eψ hw]
    exact taylor
  · intro j hj
    rw [iteratedDerivWithin_congr eω hw,iteratedDerivWithin_congr eω hz]
    exact dl j hj
  · intro i hi
    rw [iteratedDerivWithin_congr er hw,iteratedDerivWithin_congr er hz]
    exact dr i hi

end CriticalCollapse.P66ExtB
