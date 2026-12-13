module

public import CriticalCollapse.Proofs.P66ExtB.PhysicalBackground
public import CriticalCollapse.Proofs.P66ExtB.ApplicationStripInputs
public import CriticalCollapse.Proofs.P66ExtB.AttainedCornerJets
public import Mathlib.Topology.UniformSpace.HeineCantor
public import CriticalCollapse.Proofs.P66ExtB.PrescribedWithConstructedJacobian
public import CriticalCollapse.Proofs.P66ExtB.CommonDataFromJacobian
public import CriticalCollapse.Proofs.P66ExtB.BoundaryFullStripSource

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set B0 Elem NCData Geom LocRi191 C3xCont212

/-- P66-APP and P66-CORNER (P66-CLOSE §§4.2, 6.1). For a fixed
solution, positivity along the compact seam gives a nondegenerate
closed substrip on which the incoming jet comparison can be applied. -/
theorem exists_pos_closed_substrip {a b lo : ℝ} {r : ℝ × ℝ → ℝ}
    (hab : a ≤ b) (hlo : lo < 0)
    (hr : ContinuousOn r (Icc a b ×ˢ Icc lo 0))
    (hSeam : ∀ u ∈ Icc a b, 0 < r (u,0)) :
    ∃ t ∈ Ico lo 0, ∀ p ∈ Icc a b ×ˢ Icc t 0, 0 < r p := by
  have hZero : (0 : ℝ) ∈ Icc lo 0 := ⟨hlo.le, le_rfl⟩
  have hSeamCont : ContinuousOn (fun u => r (u,0)) (Icc a b) :=
    hr.comp (continuous_id.prodMk continuous_const).continuousOn (fun u hu => ⟨hu,hZero⟩)
  obtain ⟨u,hu,hMin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hSeamCont
  have hm := hSeam u hu
  have hUniform := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hr
  obtain ⟨δ,hδ,hBound⟩ := Metric.uniformContinuousOn_iff.mp hUniform _ hm
  let t := max (lo/2) (-δ/2)
  have ht : t < 0 := max_lt (by linarith) (by linarith)
  have hlot : lo ≤ t := (by linarith : lo ≤ lo/2).trans (le_max_left _ _)
  refine ⟨t,⟨hlot,ht⟩,?_⟩
  intro p hp
  have hpD : p ∈ Icc a b ×ˢ Icc lo 0 := ⟨hp.1,hlot.trans hp.2.1,hp.2.2⟩
  have hDist : dist p (p.1,(0 : ℝ)) < δ := by
    change dist (p.1,p.2) (p.1,(0 : ℝ)) < δ
    rw [dist_prod_same_left,Real.dist_eq,sub_zero,abs_of_nonpos hp.2.2]
    have hh := (le_max_right (lo/2) (-δ/2)).trans hp.2.1
    linarith
  have hNear := hBound p hpD (p.1,0) ⟨hp.1,hZero⟩ hDist
  rw [Real.dist_eq,abs_lt] at hNear
  have hLe : r (u,0) ≤ r (p.1,0) := hMin hp.1
  linarith [hNear.1]

/-- Graph node P66-APP (P66-BOOTSTRAP L169–185). The full-width
application on the physical background takes the complete attained
STRIP2-G and six-family C0-minus results on the same negative strip.
The B estimate yields positive radius on the seam. A smaller negative
neighborhood suffices for jet transport and leaves the positive width
and uniform exterior constants unchanged. -/
theorem p66App_of_attained_strip (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0)
    {CS CD η δ₁ δ₂ : ℝ} (hCS : 1 ≤ CS) (hCD : 0 ≤ CD)
    (hηn : η ≤ 1/(2*(n : ℝ))) (hηα : η ≤ 2-Elem.b0alpha n)
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < Elem.b0c n^2+1) :
    let κ := kappaLN n (b0c n) Λ
    ∃ U_E V_E CE : ℝ, 0 < U_E ∧ 0 < V_E ∧ 1 ≤ CE ∧
    let q := Elem.b0c n^2
    let A := max (max CE (4/κ)) 1
    let κJ := 128*A^2
    ∃ CP₀ > 0, ∃ CT₀ > 0, ∃ C₀ > 0,
    ∀ (a V₀ ε₀ : ℝ), a < 0 → |a| ≤ U_E → 0 < V₀ →
      V₀ ≤ V_E → V₀ ≤ κJ⁻¹ → 0 < ε₀ →
    ∃ Ω r φ : ℝ × ℝ → ℝ, IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ ∧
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
    ∀ (_hStrip2G : ∀ ε ∈ Ioo 0 ε₁, a < Elem.uEps ε →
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
            w^((n : ℝ)-2-(n : ℝ)/(q+2))*U^(q+1))),
    ∀ (_hC0Minus : ∀ ε ∈ Ioo 0 ε₁, a < Elem.uEps ε →
      let b := Elem.uEps ε
      let Q := Icc a b ×ˢ Icc (vneg ε) 0
      let Qε := Icc a b ×ˢ Icc (lo ε) 0
      ∀ u ∈ Icc a b,
      (∀ i ≤ 2,
        |((radialV Qε (rε ε))^[i] (Gt36.bondiGamma Qε (Ωε ε) (rε ε))) (u,0)-
          ((radialV Q r)^[i] (Gt36.bondiGamma Q Ω r)) (u,0)| ≤
          CD*ε*|u|^(-2-(i : ℝ)-η)) ∧
      |Gt36.bondiGammabar Qε (rε ε) (u,0)-Gt36.bondiGammabar Q r (u,0)| ≤
        CD*ε*|u|^(2-η) ∧
      (∀ j ∈ Icc (1 : ℕ) 2,
        |((radialV Qε (rε ε))^[j] (Gt36.bondiGammabar Qε (rε ε))) (u,0)-
          ((radialV Q r)^[j] (Gt36.bondiGammabar Q r)) (u,0)| ≤
          CD*ε*|u|^(-(j : ℝ)-η)) ∧
      (∀ j ∈ Icc (1 : ℕ) 2,
        |((radialV Qε (rε ε))^[j] (φε ε)) (u,0)-(1-ε)*((radialV Q r)^[j] φ) (u,0)| ≤
          CD*ε*|u|^(-(j : ℝ)-η)) ∧
      |partialU Qε (φε ε) (u,0)-(1-ε)*partialU Q φ (u,0)| ≤
        CD*ε*|u|^(1-(Elem.b0alpha n)-η) ∧
      |radialV Qε (rε ε) (partialU Qε (φε ε)) (u,0)-
        (1-ε)*radialV Q r (partialU Q φ) (u,0)| ≤ CD*ε*|u|^(-2-η)),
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
      (2*(max (max CS (CE+CD)) 4))⁻¹*|p.1|^(q+2) ≤ partialV K rout p ∧
      partialV K rout p ≤ 2*(max (max CS (CE+CD)) 4)*|p.1|^(q+2) ∧
      (2*(max (max CS (CE+CD)) 4))⁻¹*|p.1| ≤ rout p ∧ rout p ≤ 2*(max (max CS (CE+CD)) 4)*|p.1| ∧
      (2*(max (max CS (CE+CD)) 4))⁻¹ ≤ -partialU K rout p ∧ -partialU K rout p ≤ 2*(max (max CS (CE+CD)) 4) ∧
      (∀ m ∈ Icc (1 : ℕ) 3, |((partialV K)^[m] rout) p| ≤ CP₀*|p.1|^((m : ℝ)*(q+1)+1)) ∧
      (∀ i ≤ 1, |((partialV K)^[i] rout) p-((partialV K)^[i] rout) (p.1,0)| ≤
        CP₀*p.2*|p.1|^(((i : ℝ)+1)*(q+1)+1)) ∧
      (2*(max (max CS (CE+CD)) 4))⁻¹*|p.1|^q ≤ Ωout p ∧ Ωout p ≤ 2*(max (max CS (CE+CD)) 4)*|p.1|^q ∧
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
      |rout p+p.1/2| ≤ ((CE+CD)+CP₀)*|p.1|^(q+2) ∧
      |partialU K rout p+1/2| ≤ ((CE+CD)+CP₀)*|p.1|^(q+1)) ∧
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
      |partialU K φout p| ≤ C₀*|p.1|^(-1 : ℝ)) := by
  intro κ
  have hκ : 0 < κ := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity

  let q := b0c n^2
  have hqeq : q = (2*(n : ℝ)-1)/(2*(n : ℝ)) := b0c_sq_eq n hn
  have ⟨hq, hq1, hη⟩ := source_eta_bound hn hqeq (η := η)
  have hα := (b0Par_two_sub_alpha n hn).2.1
  obtain ⟨UB,VB,CE,hUB,hVB,hCE,hBackground⟩ := physicalBackground_for_p66 n hn Λ hΛ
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
  obtain ⟨UR,hUR,hRadius⟩ := p66B_uniformRadius_from_traces (C := CE) hCD
    (by linarith : -1 < q) (hη.mp hηn)
  obtain ⟨UA,hUA,CP,hCP,CT,hCT,C₀,hC₀,hApp⟩ :=
    p66App_from_full_strip_bootstrap (CB := CE+CD) (CE := CE) (CL := CL)
      (κ := κ) (κJ := κJ) hn hqeq hCS hCL hκ hκJpos hΛ hδ₁ hδ₁₂ hδ₂
  refine ⟨min UB (min UT (min UR UA)),VB,CE,
    lt_min hUB (lt_min hUT.1 (lt_min hUR.1 hUA.1)),hVB,hCE,?_⟩
  intro q₀ A₀ κJ₀
  refine ⟨CP,hCP,CT,hCT,C₀,hC₀,?_⟩
  intro a V₀ ε₀ ha haU hV₀ hV₀E hV₀J hε₀
  have haT : |a| ≤ UT := haU.trans ((min_le_right _ _).trans (min_le_left _ _))
  have haRest : |a| ≤ min UR UA :=
    haU.trans ((min_le_right _ _).trans (min_le_right _ _))
  have haB : |a| ≤ UR := haRest.trans (min_le_left _ _)
  have haA : |a| ≤ UA := haRest.trans (min_le_right _ _)
  obtain ⟨Ω,r,φ,ε₁,hε₁,hε₁₀,hGlobal,hPos,hBg,hDomain,hSlope,hRows,hMatch⟩ :=
    hBackground a V₀ ε₀ ha (haU.trans (min_le_left _ _)) hV₀ hV₀E hε₀
  refine ⟨Ω,r,φ,hGlobal,ε₁,hε₁,hε₁₀,?_⟩
  intro vneg oldS γ F lo W V dφ dω dr Ωε rε φε hStrip2G hC0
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
  have he1 : ε ≤ 1 := he.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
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
  let Q := Icc a b ×ˢ Icc (vneg ε) (0 : ℝ)
  let Qε := Icc a b ×ˢ Icc (lo ε) 0
  have habε : a < b := hb
  have hbneg : b < 0 := Elem.uEps_neg he.1
  have he0 := he₀.2
  have hloOld := (hDomain ε ⟨he.1,he0⟩).1
  have hSub := (hDomain ε ⟨he.1,he0⟩).2
  have hQ : UniqueDiffOn ℝ Q := (uniqueDiffOn_Icc habε).prod (uniqueDiffOn_Icc hloOld)
  have hBgQ := Model2.isDoubleNullSolution_mono hBg hSub hQ
  have hEps := (hStrip2G ε ⟨he.1,he0⟩ habε).1
  have hSubU : Icc a b ⊆ Ico a (0 : ℝ) := fun u hu => ⟨hu.1,hu.2.trans_lt hbneg⟩
  have hφeq := seam_partialU_eq habε hbneg hloOld hV₀
    (hBgQ.2.2.2.2.1.of_le (by norm_num)) (hPos.2.2.2.2.1.of_le (by norm_num))
    (fun _ _ => rfl)
  have hreq := seam_partialU_eq habε hbneg hloOld hV₀
    (hBgQ.2.2.2.1.of_le (by norm_num)) (hPos.2.2.2.1.of_le (by norm_num))
    (fun _ _ => rfl)
  have hTrace (u : ℝ) (hu : u ∈ Icc a b) :
      |partialU Q φ (u,0)| ≤ CE*|u|^(-1 : ℝ) ∧
      |r (u,0)+u/2| ≤ CE*|u|^(q+2) ∧
      |partialU Q r (u,0)+1/2| ≤ CE*|u|^(q+1) := by
    obtain ⟨_,_,_,hφ,_,_,hr,hru,_⟩ := hRows a ⟨le_rfl,ha⟩ (u,0) ⟨hSubU hu,le_rfl,hV₀.le⟩
    exact ⟨by rw [hφeq u hu]; exact hφ,hr,by rw [hreq u hu]; exact hru⟩
  have hd (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt (fun u => rε ε (u,0)-r (u,0))
        (partialU Qε (rε ε) (u,0)-partialU Q r (u,0)) (Icc a b) u :=
    (Calc.hasDerivWithinAt_slice_partialU (p := (u,0))
      (show (0 : ℝ) ∈ Icc _ 0 from ⟨hlo.le,le_rfl⟩)
      (hEps.2.2.2.1.differentiableOn (by norm_num) (u,0) ⟨hu,hlo.le,le_rfl⟩)).sub
    (Calc.hasDerivWithinAt_slice_partialU (p := (u,0))
      (show (0 : ℝ) ∈ Icc (vneg ε) 0 from ⟨hloOld.le,le_rfl⟩)
      (hBgQ.2.2.2.1.differentiableOn (by norm_num) (u,0) ⟨hu,hloOld.le,le_rfl⟩))
  have hDiff (u : ℝ) (hu : u ∈ Icc a b) :
      |partialU Qε (rε ε) (u,0)-partialU Q r (u,0)| ≤ CD*ε*|u|^(2-η) := by
    have ht := (hC0 ε ⟨he.1,he0⟩ habε u hu).2.1
    simp only [Gt36.bondiGammabar] at ht
    have heq : -2*partialU Qε (rε ε) (u,0)-(-2*partialU Q r (u,0)) =
        -2*(partialU Qε (rε ε) (u,0)-partialU Q r (u,0)) := by ring
    rw [heq,abs_mul] at ht
    norm_num at ht
    linarith only [ht,abs_nonneg (partialU Qε (rε ε) (u,0)-partialU Q r (u,0))]
  have hEnd : rε ε (b,0) = r (b,0) := by
    have ht := ((hStrip2G ε he₀ habε).2.1 0 ⟨hlo.le,le_rfl⟩).2.2
    have hJ := hJac ε (heJ heθ)
    have hV0 := hJ.2.2.2.2.2.2.2.1
      (show (0 : ℝ) ∈ oldS ε from ⟨hloOld.le,hV₀.le⟩)
    rw [hJ.2.2.1] at hV0
    change V ε 0 = 0 at hV0
    change rε ε (b,0) = r (b,V ε 0) at ht
    rwa [hV0] at ht
  have hRad := hRadius a b ε hbneg haB he.1.le he1
    (fun u => r (u,0)) (fun u => rε ε (u,0))
    (fun u => partialU Q r (u,0)) (fun u => partialU Qε (rε ε) (u,0))
    hd hEnd hDiff (fun u hu => (hTrace u hu).2)
  have hBoundary (u : ℝ) (hu : u ∈ Icc a b) :
      |partialU Qε (φε ε) (u,0)| ≤ (CE+CD)*|u|^(-1 : ℝ) ∧
      |rε ε (u,0)+u/2| ≤ (CE+CD)*|u|^(q+2) ∧
      |partialU Qε (rε ε) (u,0)+1/2| ≤ (CE+CD)*|u|^(q+1) ∧
      |u|/4 ≤ rε ε (u,0) ∧ rε ε (u,0) ≤ 3*|u|/4 ∧
      1/4 ≤ -partialU Qε (rε ε) (u,0) ∧ -partialU Qε (rε ε) (u,0) ≤ 3/4 := by
    have hu0 : u < 0 := hu.2.trans_lt hbneg
    have hu1 : |u| ≤ 1 := by
      rw [abs_of_neg hu0]
      rw [abs_of_neg ha] at haB
      linarith [hu.1,haB.trans hUR.2]
    have hpower : |u|^(1-Elem.b0alpha n-η) ≤ |u|^(-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (abs_pos.mpr hu0.ne) hu1 (by linarith only [hηα])
    have hDiffφ : |partialU Qε (φε ε) (u,0)-(1-ε)*partialU Q φ (u,0)| ≤ CD*|u|^(-1 : ℝ) := by
      calc
        _ ≤ CD*ε*|u|^(1-Elem.b0alpha n-η) := (hC0 ε ⟨he.1,he0⟩ habε u hu).2.2.2.2.1
        _ ≤ CD*1*|u|^(-1 : ℝ) := by gcongr
        _ = _ := by ring
    have hBase : |(1-ε)*partialU Q φ (u,0)| ≤ CE*|u|^(-1 : ℝ) := by
      rw [abs_mul]
      have hεabs : |1-ε| ≤ 1 := by rw [abs_of_nonneg (by linarith : 0 ≤ 1-ε)]; linarith [he.1]
      calc
        _ ≤ 1*(CE*|u|^(-1 : ℝ)) := by gcongr; exact (hTrace u hu).1
        _ = _ := one_mul _
    have hTriangle := abs_add_le
      (partialU Qε (φε ε) (u,0)-(1-ε)*partialU Q φ (u,0)) ((1-ε)*partialU Q φ (u,0))
    rw [sub_add_cancel] at hTriangle
    refine ⟨?_,hRad u hu⟩
    rw [add_comm CE CD,add_mul]
    exact hTriangle.trans (add_le_add hDiffφ hBase)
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
    (fun w hw => (hStrip2G ε he₀ habε).2.1 w ⟨ht.1.trans hw.1,hw.2⟩) hThird
  have hDerivU {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f Qε)
      {u : ℝ} (hu : u ∈ Icc a b) : partialU T f (u,0) = partialU Qε f (u,0) :=
    Model2.partialU_subset hTQ hTU ⟨hu,ht.2.le,le_rfl⟩ (hf (u,0) ⟨hu,hlo.le,le_rfl⟩)
  have hStrip := (hStrip2G ε he₀ habε).2.2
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
    exact h
  · have h := hBoundary u hu
    rw [← hDerivU (hEps.2.2.2.1.differentiableOn (by norm_num)) hu,
      ← hDerivU (hEps.2.2.2.2.1.differentiableOn (by norm_num)) hu] at h
    exact h

end CriticalCollapse.P66ExtB
