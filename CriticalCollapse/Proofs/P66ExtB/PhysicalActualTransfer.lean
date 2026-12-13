module

public import CriticalCollapse.Proofs.P66ExtB.PhysicalPaperBackground
public import CriticalCollapse.Proofs.P66ExtB.ActualTransferSource

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set B0 B0x287 Elem NCData EpsChainA BnChainA
open scoped ContDiff

/-- Graph node P66-TRANS (P66-BOOTSTRAP L406–420; TeX L2302–2331 and
L2686–2692). Construct the two prescribed lapses on the same physical
background as the complete Jacobian. On the positive chart the resulting
actual scalar, lapse and radius obey every transfer row. -/
theorem p66Trans_on_physical_background (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) :
    let κ := kappaLN n (b0c n) Λ
    ∃ U_E V_E CE : ℝ, 0 < U_E ∧ 0 < V_E ∧ 1 ≤ CE ∧
    let q := b0c n^2
    let A := max (max CE (4/κ)) 1
    let κJ := 128*A^2
    let K := 38*κJ^3*A^4
    ∀ (a V₀ ε₀ : ℝ), a < 0 → |a| ≤ U_E → 0 < V₀ → V₀ ≤ V_E → 0 < ε₀ →
    ∃ Ω r φ : ℝ × ℝ → ℝ,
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
           (2*(n : ℝ)*|b0VGamma n u|^(2*(n : ℝ)-1)) = 1/2) ∧
    let vneg := fun ε => b0Vchart n (vCurveEps (b0c n) Λ ε (uEps ε))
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
  obtain ⟨UB,VB,CE,hUB,hVB,hCE,hBackground⟩ :=
    physicalBackground_with_paper_data n hn Λ hΛ
  obtain ⟨UT,hUT,hTransfer⟩ := p66Trans_from_source_background n hn Λ hΛ hCE
  refine ⟨min UB UT,min VB 1,CE,lt_min hUB hUT,lt_min hVB one_pos,hCE,?_⟩
  intro q A κJ K a V₀ ε₀ ha haU hV₀ hV₀E hε₀
  obtain ⟨Ω,r,φ,ε₁,hε₁,_,hSol,hsP,hsN,hDomain,hSlope,hRows,hJets⟩ :=
    hBackground a V₀ ε₀ ha (haU.trans (min_le_left _ _)) hV₀
      (hV₀E.trans (min_le_left _ _)) hε₀
  exact ⟨Ω,r,φ,hSol,hTransfer a V₀ ε₁ ha (haU.trans (min_le_right _ _)) hV₀
    (hV₀E.trans (min_le_right _ _)) hε₁ Ω r φ hSol hsP hsN hDomain hSlope hRows hJets⟩

end CriticalCollapse.P66ExtB
