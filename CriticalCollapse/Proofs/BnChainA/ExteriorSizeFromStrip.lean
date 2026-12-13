module

public import CriticalCollapse.Proofs.P66ExtB.SourceBackgroundRestrictions
public import CriticalCollapse.Proofs.P66ExtB.CompleteStripApplication
public import CriticalCollapse.Proofs.P66ExtB.ApplicationAttainedStrip
public import CriticalCollapse.Proofs.P66ExtB.AttainedCornerJets
public import Mathlib.Topology.UniformSpace.HeineCantor
public import CriticalCollapse.Proofs.P66ExtB.PrescribedWithConstructedJacobian
public import CriticalCollapse.Proofs.P66ExtB.CommonDataFromJacobian
public import CriticalCollapse.Proofs.P66ExtB.BoundaryFullStripSource
public import CriticalCollapse.Proofs.BnChainA.ZeroSeamRadiusTransport

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set B0 Elem NCData B0x287 P51x289 Geom LocRi191 C3xCont212

/-- The full natural-width exterior size and regularity construction with
the absolute incoming radius data from the attained second strip. The
radius wave equation supplies B3, and the strip scalar bound supplies B1
at zero. This construction uses the P66 size bootstrap and corner jets
(P66-BOOTSTRAP L169–185). -/
theorem p66App_size_from_incoming_strip_data (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) (C_H : ℝ) (hCH : 1 ≤ C_H)
    {CS CR Bwidth δ₁ δ₂ q : ℝ} (hq_eq : q = Elem.b0c n^2)
    (hCS : 1 ≤ CS) (hBwidth : 0 ≤ Bwidth)
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < Elem.b0c n^2+1) :
    let κ := kappaLN n (b0c n) Λ
    ∃ U_E V_E CE CB : ℝ, 0 < U_E ∧ 0 < V_E ∧ 1 ≤ CE ∧ 0 < CB ∧
    let A := max (max CE (4/κ)) 1
    let κJ := 128*A^2
    ∃ CP₀ > 0, ∃ CT₀ > 0, ∃ C₀ > 0,
    ∀ (a V₀ ε₀ : ℝ), a < 0 → |a| ≤ U_E → 0 < V₀ →
      V₀ ≤ V_E → V₀ ≤ κJ⁻¹ → 0 < ε₀ →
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
    ∀ (B : ExteriorBackground 3 n Λ κ C_H a) (F₀ : ExteriorAuxiliaryFamily B V₀),
      localCkLimit 3 a V₀ F₀.lapse Ω →
      localCkLimit 4 a V₀ F₀.radius r →
      localCkLimit 3 a V₀ F₀.scalar φ →
    ∃ ε₁ > 0, ε₁ ≤ ε₀ ∧
    let vneg := fun ε => b0Vchart n (vCurveEps (b0c n) Λ ε (uEps ε))
    let oldS := fun ε => Icc (vneg ε) V₀
    let γ := fun ε v => Ω (Elem.uEps ε,v)/derivWithin (fun v => r (Elem.uEps ε,v)) (oldS ε) v
    let F := fun ε v => ∫ t in (0 : ℝ)..v, (2*|Elem.uEps ε|^q/γ ε t)^(ε*(2-ε))
    let lo := fun ε => F ε (vneg ε)
    let W := fun ε => F ε V₀
    let V := fun ε => Function.invFunOn (F ε) (oldS ε)
    let dφ := fun ε w => (1-ε)*φ (Elem.uEps ε,V ε w)
    let dω := fun ε w => -ε*q*(2-ε)*Real.log |Elem.uEps ε|+Real.log (Ω (Elem.uEps ε,V ε w))
    let dr := fun ε w => r (Elem.uEps ε,V ε w)
    ∀ Ωε rε φε : ℝ → ℝ × ℝ → ℝ,
    ∀ (_hAttainedStrip : ∀ ε ∈ Ioo 0 ε₁, a < Elem.uEps ε →
      let D := Icc a (Elem.uEps ε) ×ˢ Icc (lo ε) 0
      IsDoubleNullSolution 3 Λ D (Ωε ε) (rε ε) (φε ε) ∧
      (∀ w ∈ Icc (lo ε) 0,
        φε ε (Elem.uEps ε,w) = dφ ε w ∧
        Real.log (Ωε ε (Elem.uEps ε,w)) = dω ε w ∧
        rε ε (Elem.uEps ε,w) = dr ε w) ∧
      ∀ p ∈ D,
        let U := |p.1|
        let w := |p.2|
        let H := U^(q+2)+w^(2*(n : ℝ)-1)
        CS⁻¹*H ≤ partialV D (rε ε) p ∧ partialV D (rε ε) p ≤ CS*H ∧
        CS⁻¹*(U^q/H) ≤ Gt36.bondiGamma D (Ωε ε) (rε ε) p ∧
        Gt36.bondiGamma D (Ωε ε) (rε ε) p ≤ CS*(U^q/H) ∧
        CS⁻¹*U^q ≤ (Ωε ε) p ∧ (Ωε ε) p ≤ CS*U^q ∧
        |partialV D (φε ε) p| ≤ CS*(U^(q+1)+w^((n : ℝ)-1)*U^(-1/2 : ℝ)) ∧
        |partialV D (fun p => Real.log ((Ωε ε) p)) p| ≤
          CS*(U^(q+1)+w^((n : ℝ)-1-(n : ℝ)/(q+2))) ∧
        |((partialV D)^[2] (rε ε)) p| ≤
          CS*(U^(2*q+3)+U^(q+2)*w^((n : ℝ)-1-(n : ℝ)/(q+2))+w^(2*(n : ℝ)-2)) ∧
        |((partialV D)^[2] (φε ε)) p| ≤ CS*(U^(2*q+2)+w^((n : ℝ)-2)*U^(-1/2 : ℝ)) ∧
        |((partialV D)^[2] (fun p => Real.log ((Ωε ε) p))) p| ≤
          CS*(U^(2*q+2)+w^((n : ℝ)-2-(n : ℝ)/(q+2))) ∧
        |((partialV D)^[3] (rε ε)) p| ≤
          CS*(U^(3*q+4)+U^(q+2)*w^((n : ℝ)-2-(n : ℝ)/(q+2))+w^(2*(n : ℝ)-3)) ∧
        |((partialV D)^[3] (φε ε)) p| ≤
          CS*(U^(3*q+3)+w^((n : ℝ)-3)*U^(-1/2 : ℝ)+
            w^((n : ℝ)-2-(n : ℝ)/(q+2))*U^(q+1)) ∧
        |partialU D (φε ε) p| ≤ CS*U^(-1 : ℝ)),
    (∀ ε ∈ Ioo 0 ε₁, a < Elem.uEps ε →
      let b := Elem.uEps ε
      let Qε := Icc a b ×ˢ Icc (lo ε) 0
      |lo ε| ≤ 1 ∧ |lo ε|^(2*(n : ℝ)-1+1) ≤ Bwidth*|b|^(q+2) ∧
      ∀ u ∈ Icc a b,
        |rε ε (u,lo ε)-|u|/2| ≤ CR*|u|^(q+2) ∧
        |partialU Qε (rε ε) (u,lo ε)+1/2| ≤ CR*|u|^2) →
    ∃ δ > 0, ∀ ε ∈ Ioo 0 δ,
    let b := Elem.uEps ε
    a < b ∧ ε < ε₁ ∧ lo ε < 0 ∧ 0 < W ε ∧ W ε ≤ 1 ∧
    let XB := fun u => ((rε ε) (u,0),Real.log ((Ωε ε) (u,0)),(φε ε) (u,0))
    let XL := fun w => ((dr ε) w,(dω ε) w,(dφ ε) w)
    ∃ m : BackwardDevelopment 2 Λ (kR a b 0 (W ε)) (dataR a b 0 (W ε)) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum b XB XL p).2.1)
      (fun p => (rectangleDatum b XB XL p).1)
      (fun p => (rectangleDatum b XB XL p).2.2),
    IsMaximalBackwardDevelopment m ∧
    let Dmax := m.domain
    let Ωout := m.lapse
    let rout := m.radius
    let φout := m.scalar
    let K := Icc a b ×ˢ Icc 0 (W ε)
    Dmax = K ∧ IsDoubleNullSolution 3 Λ K Ωout rout φout ∧
    (∀ p ∈ K,
      (2*(max (max CS CB) 4))⁻¹*|p.1|^(q+2) ≤ partialV K rout p ∧
      partialV K rout p ≤ 2*(max (max CS CB) 4)*|p.1|^(q+2) ∧
      (2*(max (max CS CB) 4))⁻¹*|p.1| ≤ rout p ∧ rout p ≤ 2*(max (max CS CB) 4)*|p.1| ∧
      (2*(max (max CS CB) 4))⁻¹ ≤ -partialU K rout p ∧ -partialU K rout p ≤ 2*(max (max CS CB) 4) ∧
      (∀ m ∈ Icc (1 : ℕ) 3, |((partialV K)^[m] rout) p| ≤ CP₀*|p.1|^((m : ℝ)*(q+1)+1)) ∧
      (∀ i ≤ 1, |((partialV K)^[i] rout) p-((partialV K)^[i] rout) (p.1,0)| ≤
        CP₀*p.2*|p.1|^(((i : ℝ)+1)*(q+1)+1)) ∧
      (2*(max (max CS CB) 4))⁻¹*|p.1|^q ≤ Ωout p ∧ Ωout p ≤ 2*(max (max CS CB) 4)*|p.1|^q ∧
      (∀ j ∈ Icc (1 : ℕ) 2, |((partialV K)^[j] (fun p => Real.log (Ωout p))) p| ≤
        CP₀*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 2, |((partialV K)^[j] φout) p| ≤ CP₀*|p.1|^((j : ℝ)*(q+1))) ∧
      |partialU K φout p| ≤ CP₀*|p.1|^(-1 : ℝ) ∧
      (∀ i ≤ 1,
        |partialU K ((partialV K)^[i] φout) p-partialU K ((partialV K)^[i] φout) (p.1,0)| ≤
          CP₀*p.2*|p.1|^(((i : ℝ)+1)*(q+1)-1)) ∧
      (∀ i ≤ 1,
        |partialU K ((partialV K)^[i] rout) p-partialU K ((partialV K)^[i] rout) (p.1,0)| ≤
          CP₀*p.2*|p.1|^(((i : ℝ)+1)*(q+1)))) ∧
    (∀ p ∈ K,
      |((partialV K)^[3] φout) p| ≤ CT₀*|p.1|^(3*(q+1)) ∧
      |((partialV K)^[3] (fun p => Real.log (Ωout p))) p| ≤ CT₀*|p.1|^(3*(q+1)) ∧
      |((partialV K)^[4] rout) p| ≤ CT₀*|p.1|^(4*(q+1)+1) ∧
      |partialU K ((partialV K)^[2] φout) p| ≤ CT₀*|p.1|^(2*(q+1)-1)) ∧
    (∀ p ∈ K,
      |rout p+p.1/2| ≤ (CB+CP₀)*|p.1|^(q+2) ∧
      |partialU K rout p+1/2| ≤ (CB+CP₀)*|p.1|^(q+1)) ∧
    (∀ p ∈ K,
      |rout p+p.1/2| ≤ C₀*|p.1|^(q+2) ∧
      |partialU K rout p+1/2| ≤ C₀*|p.1|^(q+1) ∧
      C₀⁻¹*|p.1|^(q+2) ≤ partialV K rout p ∧ partialV K rout p ≤ C₀*|p.1|^(q+2) ∧
      (∀ i ≤ 4, |((partialV K)^[i] rout) p| ≤ C₀*|p.1|^((i : ℝ)*(q+1)+1)) ∧
      C₀⁻¹*|p.1|^q ≤ Ωout p ∧ Ωout p ≤ C₀*|p.1|^q ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV K)^[j] (fun p => Real.log (Ωout p))) p| ≤ C₀*|p.1|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV K)^[j] φout) p| ≤ C₀*|p.1|^((j : ℝ)*(q+1))) ∧
      |partialU K φout p| ≤ C₀*|p.1|^(-1 : ℝ)) ∧
    let c := fun j u => ((partialV Dmax)^[j] φout) (u,0)
    let ψ := fun p => φout p-Ren227.taylorVPart 2 c 0 p
    IsDoubleNullSolution 2 Λ K Ωout rout φout ∧
    (∀ p ∈ K, 0 < Ωout p ∧ 0 < rout p) ∧
    (∀ p ∈ Dmax, ∀ i ≤ 2-1,
      |((partialV Dmax)^[i+1] rout) p-((partialV Dmax)^[i+1] rout) (p.1,0)| ≤
        (1/2)*p.2*|p.1|^(((i:ℝ)+1)*(q+1)+1+δ₁) ∧
      |((partialV Dmax)^[i] (fun p => Real.log (Ωout p))) p-
        ((partialV Dmax)^[i] (fun p => Real.log (Ωout p))) (p.1,0)| ≤
        (1/2)*p.2*|p.1|^((i:ℝ)*(q+1)+δ₂) ∧
      P5a288.exteriorFluxU Dmax ψ b i p ≤ (1/2)*p.2^2*|p.1|^(2*((i:ℝ)+1)*(q+1)) ∧
      P5a288.exteriorEnergyV Dmax ψ b i p ≤ (1/2)*p.2^2*|p.1|^(2*((i:ℝ)+1)*(q+1))) ∧
    (∀ G : Set (ℝ × ℝ), IsBPast K G → G ⊆ Dmax →
      (∀ p ∈ G, ∀ i ≤ 2-1,
        |((partialV Dmax)^[i+1] rout) p-((partialV Dmax)^[i+1] rout) (p.1,0)| ≤
          p.2*|p.1|^(((i:ℝ)+1)*(q+1)+1+δ₁) ∧
        |((partialV Dmax)^[i] (fun p => Real.log (Ωout p))) p-
          ((partialV Dmax)^[i] (fun p => Real.log (Ωout p))) (p.1,0)| ≤
          p.2*|p.1|^((i:ℝ)*(q+1)+δ₂) ∧
        P5a288.exteriorFluxU Dmax ψ b i p ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*(q+1)) ∧
        P5a288.exteriorEnergyV Dmax ψ b i p ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*(q+1))) →
      ∀ p ∈ G, (2*(max (max CS CB) 4))⁻¹*|b| ≤ rout p ∧
        (2*(max (max CS CB) 4))⁻¹*|b|^((q+1)+1) ≤ partialV Dmax rout p ∧ Ωout p ≤ 2*(max (max CS CB) 4)) ∧
    (∀ i ≤ 2-1,
      ContinuousOn (P5a288.exteriorQ1 Dmax Dmax rout rout (q+1) δ₁ i) Dmax ∧
      ContinuousOn (P5a288.exteriorQ2 Dmax Dmax Ωout Ωout (q+1) δ₂ i) Dmax ∧
      ContinuousOn (P5a288.exteriorQ3 Dmax ψ b (q+1) i) Dmax ∧
      ContinuousOn (P5a288.exteriorQ4 Dmax ψ b (q+1) i) Dmax) ∧
    (∀ p ∈ Dmax, ∃ M : ℝ, 0 < M ∧
      ∀ z ∈ Icc p.1 b ×ˢ Icc 0 p.2, |((partialV Dmax)^[2] ψ) z| ≤ M*z.2) ∧
    EqOn Ωout (fun p => Real.exp (rectangleDatum b XB XL p).2.1) (dataR a b 0 (W ε)) ∧
    EqOn rout (fun p => (rectangleDatum b XB XL p).1) (dataR a b 0 (W ε)) ∧
    EqOn φout (fun p => (rectangleDatum b XB XL p).2.2) (dataR a b 0 (W ε)) := by
  subst q
  intro κ
  have hκ : 0 < κ := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity

  let q := b0c n^2
  have hqeq : q = (2*(n : ℝ)-1)/(2*(n : ℝ)) := b0c_sq_eq n hn
  have ⟨hq, hq1, _⟩ := source_eta_bound hn hqeq (η := 0)
  have hα := (b0Par_two_sub_alpha n hn).2.1
  obtain ⟨UB,VB,CE,hUB,hVB,hCE,hBackground⟩ := p66_source_background_restrictions n hn Λ hΛ C_H hCH
  let A := max (max CE (4/κ)) 1
  let κJ := 128*A^2
  let K := 38*κJ^3*A^4
  let CL := 5*K^3*CE
  have hA : 1 ≤ A := le_max_right _ _
  have hκJ : 1 ≤ κJ := by dsimp [κJ]; nlinarith
  have hκJpos : 0 < κJ := by linarith
  have hK : 1 ≤ K := by
    dsimp [K]
    exact (show (1 : ℝ) ≤ 38 by norm_num).trans
      ((le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hκJ)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hA)))
  have hCL : 1 ≤ CL := by
    dsimp [CL]
    exact (show (1 : ℝ) ≤ 5 by norm_num).trans
      ((le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hK)).trans
        (le_mul_of_one_le_right (by positivity) hCE))
  obtain ⟨UT,hUT,hResult⟩ := p66Trans_prescribed_with_constructed_jacobian hCE hκ hq hq1 hα
  let Cstrip := max CS CR
  have hS : 0 ≤ CS := (by norm_num : (0 : ℝ) ≤ 1).trans hCS
  have hStripConst : 0 ≤ Cstrip := hS.trans (le_max_left _ _)
  have hm : (0 : ℝ) ≤ 2*(n : ℝ)-1 := by
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  obtain ⟨C,hC,UR,hUR,hRadius⟩ :=
    BnChainA.bnasm_zero_seam_radius_from_strip (Λ := Λ) hq hq1 hm hStripConst hBwidth
  let CB := max CS C
  have hCB : 0 < CB := hC.trans_le (le_max_right _ _)
  obtain ⟨UA,hUA,CP,hCP,CT,hCT,C₀,hC₀,hApp⟩ :=
    p66App_complete_from_strip_data (CB := CB) (CE := CE) (CL := CL)
      (κ := κ) (κJ := κJ) hn hqeq hCS hCL hκ hκJpos hΛ hδ₁ hδ₁₂ hδ₂
  refine ⟨min UB (min UT (min UR UA)),VB,CE,CB,
    lt_min hUB (lt_min hUT.1 (lt_min hUR.1 hUA.1)),hVB,hCE,hCB,?_⟩
  intro A₀ κJ₀
  refine ⟨CP,hCP,CT,hCT,C₀,hC₀,?_⟩
  intro a V₀ ε₀ ha haU hV₀ hV₀E hV₀J hε₀ Ω r φ hSol B F₀ hLimitΩ hLimitR hLimitφ
  have haT : |a| ≤ UT := haU.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haRest : |a| ≤ min UR UA :=
    haU.trans ((min_le_right _ _).trans (min_le_right _ _))
  have haB : |a| ≤ UR := haRest.trans (min_le_left _ _)
  have haA : |a| ≤ UA := haRest.trans (min_le_right _ _)
  obtain ⟨ε₁,hε₁,hε₁₀,hPos,hBg,hDomain,hSlope,hRows,hMatch⟩ :=
    hBackground a V₀ ε₀ ha (haU.trans (min_le_left _ _)) hV₀ hV₀E hε₀ Ω r φ hSol B F₀ hLimitΩ hLimitR hLimitφ
  refine ⟨ε₁,hε₁,hε₁₀,?_⟩
  intro vneg oldS γ F lo W V dφ dω dr Ωε rε φε hAttainedStrip hIncoming
  let N := fun ε => Icc a (Elem.uEps ε) ×ˢ Icc (vneg ε) 0
  let D := Ico a (0 : ℝ) ×ˢ Icc 0 V₀
  let M := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 < 0 ∧ b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
  obtain ⟨dJ,hdJ,hJac⟩ := p66Jac_from_background_rows hCE hκ hq hq1 hα
    a V₀ ε₁ Λ ha hV₀ hε₁ Ω r φ vneg M hPos hBg hDomain hSlope hRows hMatch
  obtain ⟨dT,hdT,hTrans⟩ := hResult a V₀ ε₁ Λ ha haT
    hV₀ hε₁ Ω r φ vneg M hPos hBg hDomain hSlope hRows hMatch
  obtain ⟨dC,hdC,hCut⟩ := cutoff_uniform_threshold (abs_pos.mpr ha.ne) hε₁
  let θ := min dJ dC
  have hθ : 0 < θ := lt_min hdJ hdC.1
  have heJ {ε : ℝ} (he : ε ∈ Ioo 0 θ) : ε ∈ Ioo 0 dJ :=
    ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  have he₁ {ε : ℝ} (he : ε ∈ Ioo 0 θ) : ε ∈ Ioo 0 ε₁ :=
    (hCut ε ⟨he.1,he.2.trans_le (min_le_right _ _)⟩).1
  have hab {ε : ℝ} (he : ε ∈ Ioo 0 θ) : a < Elem.uEps ε := by
    have hh := (hCut ε ⟨he.1,he.2.trans_le (min_le_right _ _)⟩).2.2
    rw [abs_of_neg (Elem.uEps_neg he.1),abs_of_neg ha] at hh
    linarith
  have hNeg {ε : ℝ} (he : ε ∈ Ioo 0 θ) :=
    Model2.isDoubleNullSolution_mono hBg (hDomain ε (he₁ he)).2
      ((uniqueDiffOn_Icc (hab he)).prod (uniqueDiffOn_Icc (hDomain ε (he₁ he)).1))
  have hLocalMatch : ∀ ε ∈ Ioo 0 θ, ∀ u ∈ Icc a (Elem.uEps ε),
      (∀ j ≤ 3, ((partialV D)^[j] φ) (u,0) = ((partialV (N ε))^[j] φ) (u,0)) ∧
      (∀ j ≤ 3, ((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0) =
        ((partialV (N ε))^[j] (fun p => Real.log (Ω p))) (u,0)) ∧
      (∀ j ≤ 4, ((partialV D)^[j] r) (u,0) = ((partialV (N ε))^[j] r) (u,0)) := by
    intro ε he u hu
    have huI : u ∈ Ico a 0 := ⟨hu.1,hu.2.trans_lt (Elem.uEps_neg he.1)⟩
    obtain ⟨hlo₀,hSub⟩ := hDomain ε (he₁ he)
    have hp : (u,0) ∈ N ε := ⟨hu,hlo₀.le,le_rfl⟩
    have hQ : UniqueDiffOn ℝ (N ε) := (hNeg he).2.1
    have hω : ContDiffOn ℝ 3 (fun p => Real.log (Ω p)) M :=
      hBg.2.2.1.log (fun p hp => (hBg.2.2.2.2.2.1 p hp).ne')
    obtain ⟨_,_,_,hφ,hωj,hr⟩ := hMatch u huI
    exact ⟨fun j hj => (hφ j hj).trans
        (Ren227.iterate_partialV_subset hSub hQ hBg.2.1 hBg.2.2.2.2.1 hj hp).symm,
      fun j hj => (hωj j hj).trans
        (Ren227.iterate_partialV_subset hSub hQ hBg.2.1 hω hj hp).symm,
      fun j hj => (hr j hj).trans
        (Ren227.iterate_partialV_subset hSub hQ hBg.2.1 hBg.2.2.2.1 hj hp).symm⟩
  obtain ⟨dD,hdD,hData⟩ := prescribedData_from_jacobian (CE := CE) (κ := κ) (q := b0c n^2)
    a V₀ θ Λ ha hV₀ hθ Ω r φ vneg hPos
    (fun ε he => (hDomain ε (he₁ he)).1) (fun _ he => hNeg he)
    (fun ε he => ⟨(hJac ε (heJ he)).1,he.2,(hJac ε (heJ he)).2.2⟩) hLocalMatch
  refine ⟨min (min dD dT) (min θ 1),lt_min (lt_min hdD hdT) (lt_min hθ one_pos),?_⟩
  intro ε he b
  have heD : ε ∈ Ioo 0 dD :=
    ⟨he.1,(he.2.trans_le (min_le_left _ _)).trans_le (min_le_left _ _)⟩
  have heT : ε ∈ Ioo 0 dT :=
    ⟨he.1,(he.2.trans_le (min_le_left _ _)).trans_le (min_le_right _ _)⟩
  have heθ : ε ∈ Ioo 0 θ := ⟨he.1,he.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hb : a < b := hab heθ
  have he₀ := he₁ heθ
  obtain ⟨_,_,hlo,hW,_,_,hdφ,hdω,hdr⟩ := hData ε heD
  have hThird : ∀ w ∈ Icc 0 (W ε),
      |iteratedDerivWithin 3 (dφ ε) (Icc 0 (W ε)) w| ≤ CL*|b|^(3*((b0c n^2)+1)) := by
    intro w hw
    exact ((hTrans ε heT).2.2.2 w hw).1 3 (by norm_num)
  let Qε := Icc a b ×ˢ Icc (lo ε) 0
  have habε : a < b := hb
  have hbneg : b < 0 := Elem.uEps_neg he.1
  have he0 := he₀.2
  have hEps := (hAttainedStrip ε he₀ habε).1
  have hPoint := (hAttainedStrip ε he₀ habε).2.2
  obtain ⟨hWidth1,hWidthPower,hRadiusData⟩ := hIncoming ε he₀ habε
  have hRadiusRows := hRadius habε hbneg haB hlo hWidth1 hEps hWidthPower
    (fun u hu => by
      obtain ⟨hr,hru⟩ := hRadiusData u hu
      exact ⟨hr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
        hru.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg |u|))⟩)
    (fun p hp => by
      have h := hPoint p hp
      dsimp only at h
      refine ⟨(by positivity : 0 ≤ CS⁻¹*(|p.1|^(q+2)+|p.2|^(2*(n : ℝ)-1))).trans h.1,
        h.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
        h.2.2.2.2.2.1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩)
  have hBoundary (u : ℝ) (hu : u ∈ Icc a b) :
      |partialU Qε (φε ε) (u,0)| ≤ CB*|u|^(-1 : ℝ) ∧
      |rε ε (u,0)+u/2| ≤ CB*|u|^(q+2) ∧
      |partialU Qε (rε ε) (u,0)+1/2| ≤ CB*|u|^(q+1) ∧
      |u|/4 ≤ rε ε (u,0) ∧ rε ε (u,0) ≤ 3*|u|/4 ∧
      1/4 ≤ -partialU Qε (rε ε) (u,0) ∧ -partialU Qε (rε ε) (u,0) ≤ 3/4 := by
    obtain ⟨hr,hru,hcomparisons⟩ := hRadiusRows u hu
    have hScalar := (hPoint (u,0) ⟨hu,hlo.le,le_rfl⟩).2.2.2.2.2.2.2.2.2.2.2.2.2
    exact ⟨hScalar.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      hr.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
      hru.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),hcomparisons⟩
  have hWidth := (hJac ε (heJ heθ)).2.2.2.2.2.2.2.2.2.2.2.1
  have hW1 := hWidth.trans ((mul_le_mul_of_nonneg_left hV₀J hκJpos.le).trans_eq
    (mul_inv_cancel₀ hκJpos.ne'))
  obtain ⟨t,ht,hPositive⟩ := exists_pos_closed_substrip habε.le hlo
    hEps.2.2.2.1.continuousOn (fun u hu =>
      (div_pos (abs_pos.mpr (hu.2.trans_lt hbneg).ne) (by norm_num : (0 : ℝ) < 4)).trans_le
        (hBoundary u hu).2.2.2.1)
  let T := Icc a b ×ˢ Icc t (0 : ℝ)
  have hTQ : T ⊆ Qε := fun _ hp => ⟨hp.1,ht.1.trans hp.2.1,hp.2.2⟩
  have hTU : UniqueDiffOn ℝ T := (uniqueDiffOn_Icc habε).prod (uniqueDiffOn_Icc ht.2)
  have hSolT := Model2.isDoubleNullSolution_mono hEps hTQ hTU
  have hLog : ContDiffOn ℝ 3 (fun p => Real.log (Ωε ε p)) Qε :=
    hEps.2.2.1.log (fun p hp => (hEps.2.2.2.2.2.1 p hp).ne')
  have jetsR {j : ℕ} (hj : j ≤ 4) :=
    Ren227.iterate_partialV_subset hTQ hTU hEps.2.1 hEps.2.2.2.1 hj
  have jetsPhi {j : ℕ} (hj : j ≤ 3) :=
    Ren227.iterate_partialV_subset hTQ hTU hEps.2.1 hEps.2.2.2.2.1 hj
  have jetsLog {j : ℕ} (hj : j ≤ 3) :=
    Ren227.iterate_partialV_subset hTQ hTU hEps.2.1 hLog hj
  have rV (p : ℝ × ℝ) (hp : p ∈ T) : partialV T (rε ε) p = partialV Qε (rε ε) p :=
    jetsR (j := 1) (by norm_num) hp
  have phiV (p : ℝ × ℝ) (hp : p ∈ T) : partialV T (φε ε) p = partialV Qε (φε ε) p :=
    jetsPhi (j := 1) (by norm_num) hp
  have logV (p : ℝ × ℝ) (hp : p ∈ T) :
      partialV T (fun p => Real.log (Ωε ε p)) p = partialV Qε (fun p => Real.log (Ωε ε p)) p :=
    jetsLog (j := 1) (by norm_num) hp
  obtain ⟨hCφ,hCω,hCr,hRemainder,hSeam⟩ := cornerJets_of_attained_data
    (U := b) (β := b0c n^2+1) habε ht.2 hW (zero_le_one.trans hCL) hSolT hPositive
    (hdφ.mono (fun _ hw => ⟨ht.1.trans hw.1,hw.2⟩))
    (hdω.mono (fun _ hw => ⟨ht.1.trans hw.1,hw.2⟩))
    (hdr.mono (fun _ hw => ⟨ht.1.trans hw.1,hw.2⟩))
    (fun w hw => (hAttainedStrip ε he₀ habε).2.1 w ⟨ht.1.trans hw.1,hw.2⟩) hThird
  have hDerivU {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f Qε)
      {u : ℝ} (hu : u ∈ Icc a b) : partialU T f (u,0) = partialU Qε f (u,0) :=
    Model2.partialU_subset hTQ hTU ⟨hu,ht.2.le,le_rfl⟩ (hf (u,0) ⟨hu,hlo.le,le_rfl⟩)
  have hStrip := (hAttainedStrip ε he₀ habε).2.2
  have hPointwise := fun p hp => hStrip p (hTQ hp)
  have hG := fun (p : ℝ × ℝ) (hp : p ∈ T) =>
    show Gt36.bondiGamma T (Ωε ε) (rε ε) p = Gt36.bondiGamma Qε (Ωε ε) (rε ε) p by
      simp only [Gt36.bondiGamma,rV p hp]
  refine ⟨habε,he0,hlo,hW,hW1,?_⟩
  refine hApp a b t (W ε) habε hbneg haA ht.2 hW hW1
    (Ωε ε) (rε ε) (φε ε) (dφ ε) (dω ε) (dr ε) hPositive ⟨hSolT,?_⟩
    (fun u hu => ?_) (hTrans ε heT) ⟨hCφ,hCω,hCr,hSeam,hRemainder⟩
  · intro p hp
    change p ∈ T at hp
    have h := hPointwise p hp
    dsimp only at h
    rw [← rV p hp, ← phiV p hp, ← logV p hp, ← hG p hp,
      ← jetsR (j := 2) (by norm_num) hp, ← jetsR (j := 3) (by norm_num) hp,
      ← jetsPhi (j := 2) (by norm_num) hp, ← jetsPhi (j := 3) (by norm_num) hp,
      ← jetsLog (j := 2) (by norm_num) hp] at h
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,_⟩ := h
    exact ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13⟩
  · have h := hBoundary u hu
    rw [← hDerivU (hEps.2.2.2.1.differentiableOn (by norm_num)) hu,
      ← hDerivU (hEps.2.2.2.2.1.differentiableOn (by norm_num)) hu] at h
    exact h

end CriticalCollapse.P66ExtB
