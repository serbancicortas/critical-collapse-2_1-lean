module

public import CriticalCollapse.Proofs.P66ExtB.ApplicationData
public import CriticalCollapse.Proofs.P66ExtB.BootstrapFunctionals

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set

/-- Graph node P66-APP (P66-BOOTSTRAP §4; §5): the
full-conclusion conditional application to the actual data. Constants
U, CP, CT are the source predecessor choices, fixed before every cone,
width, cutoff and field. Retain every E/A/P1-P5/BS3/N clause of P52P
at k=2 and the entire TOP conclusion. Retain full STRIP2-G, TRANS,
CORNER and B conclusions for the actual data instance; ApplicationData
proves their compatible B/L registration. The remaining dependency
instantiation is explicit rather than an unconditional existence claim.
The domain is the full natural positive width W; no common-width
restriction is introduced. -/
theorem p66App_of_full_bootstrap_conclusions {n : ℕ} (hn : 4 ≤ n)
    {q C CB CE CL κ κJ Λ U CP CT δ₁ δ₂ : ℝ}
    (hq : q = (2*(n : ℝ)-1)/(2*(n : ℝ))) (hC : 1 ≤ C)
    (hU : U ∈ Ioc (0 : ℝ) 1) (hCP : 0 < CP) (hCT : 0 < CT) :
    ∃ U₀ ∈ Ioc (0 : ℝ) 1, ∃ CP₀ > 0, ∃ CT₀ > 0, ∃ C₀ > 0,
    ∀ a b lo W : ℝ, a < b → b < 0 → |a| ≤ U₀ → lo < 0 → 0 < W → W ≤ 1 →
    ∀ (Ω r φ : ℝ × ℝ → ℝ) (dφ dω dr : ℝ → ℝ) (Jφ Jω Jr : ℕ → ℕ → ℝ → ℝ),
    ∀ (_hStrip2G :
      let D := Icc a b ×ˢ Icc lo 0
      IsDoubleNullSolution 3 Λ D Ω r φ ∧
      ∀ p ∈ D,
        let U := |p.1|
        let w := |p.2|
        let H := U^(q+2)+w^(2*(n : ℝ)-1)
        C⁻¹*H ≤ partialV D r p ∧ partialV D r p ≤ C*H ∧
        C⁻¹*(U^q/H) ≤ Gt36.bondiGamma D Ω r p ∧
        Gt36.bondiGamma D Ω r p ≤ C*(U^q/H) ∧
        C⁻¹*U^q ≤ Ω p ∧ Ω p ≤ C*U^q ∧
        |partialU D φ p| ≤ C*U^(-1 : ℝ) ∧
        |partialV D φ p| ≤ C*(U^(q+1)+w^((n : ℝ)-1)*U^(-1/2 : ℝ)) ∧
        |partialV D (fun p => Real.log (Ω p)) p| ≤
          C*(U^(q+1)+w^((n : ℝ)-1-(n : ℝ)/(q+2))) ∧
        |((partialV D)^[2] r) p| ≤
          C*(U^(2*q+3)+U^(q+2)*w^((n : ℝ)-1-(n : ℝ)/(q+2))+w^(2*(n : ℝ)-2)) ∧
        |((partialV D)^[2] φ) p| ≤ C*(U^(2*q+2)+w^((n : ℝ)-2)*U^(-1/2 : ℝ)) ∧
        |((partialV D)^[2] (fun p => Real.log (Ω p))) p| ≤
          C*(U^(2*q+2)+w^((n : ℝ)-2-(n : ℝ)/(q+2))) ∧
        |((partialV D)^[3] r) p| ≤
          C*(U^(3*q+4)+U^(q+2)*w^((n : ℝ)-2-(n : ℝ)/(q+2))+w^(2*(n : ℝ)-3)) ∧
        |((partialV D)^[3] φ) p| ≤
          C*(U^(3*q+3)+w^((n : ℝ)-3)*U^(-1/2 : ℝ)+
            w^((n : ℝ)-2-(n : ℝ)/(q+2))*U^(q+1))),
    ∀ (_hP66B : ∀ u ∈ Icc a b,
      let D := Icc a b ×ˢ Icc lo 0
      |partialU D φ (u,0)| ≤ CB*|u|^(-1 : ℝ) ∧
      |r (u,0)+u/2| ≤ CB*|u|^(q+2) ∧
      |partialU D r (u,0)+1/2| ≤ CB*|u|^(q+1) ∧
      |u|/4 ≤ r (u,0) ∧ r (u,0) ≤ 3*|u|/4 ∧
      1/4 ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ 3/4),
    ∀ (_hP66Trans :
    ContDiffOn ℝ 3 dφ (Icc 0 W) ∧ ContDiffOn ℝ 3 dω (Icc 0 W) ∧
    ContDiffOn ℝ 4 dr (Icc 0 W) ∧
    ∀ w ∈ Icc 0 W,
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j dφ (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j dω (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*(q+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j dr (Icc 0 W) w| ≤ CL*|b|^((j : ℝ)*(q+1)+1)) ∧
      (κ/4)/κJ*|b|^((q+1)+1) ≤ derivWithin dr (Icc 0 W) w ∧
      derivWithin dr (Icc 0 W) w ≤ κJ*CE*|b|^((q+1)+1) ∧
      iteratedDerivWithin 2 dr (Icc 0 W) w =
        derivWithin dω (Icc 0 W) w*derivWithin dr (Icc 0 W) w-
          dr w*(derivWithin dφ (Icc 0 W) w)^2 ∧
      (|(exteriorPsi dφ (fun j => iteratedDerivWithin j dφ (Icc 0 W) 0)) w| ≤ CL*w^3*|b|^(3*(q+1)) ∧
        |derivWithin (exteriorPsi dφ (fun j => iteratedDerivWithin j dφ (Icc 0 W) 0)) (Icc 0 W) w| ≤ CL*w^2*|b|^(3*(q+1)) ∧
        |iteratedDerivWithin 2 (exteriorPsi dφ (fun j => iteratedDerivWithin j dφ (Icc 0 W) 0)) (Icc 0 W) w| ≤ CL*w*|b|^(3*(q+1))) ∧
      (∀ j ≤ 1,
        |iteratedDerivWithin j dω (Icc 0 W) w-iteratedDerivWithin j dω (Icc 0 W) 0| ≤
          CL*w*|b|^(((j : ℝ)+1)*(q+1))) ∧
      (∀ i ≤ 1,
        |iteratedDerivWithin (i+1) dr (Icc 0 W) w-iteratedDerivWithin (i+1) dr (Icc 0 W) 0| ≤
          CL*w*|b|^(((i : ℝ)+2)*(q+1)+1))),
    ∀ (_hP66Corner :
      let D := Icc a b ×ˢ Icc lo 0
      (∀ j ≤ 3, ((partialV D)^[j] φ) (b,0) = iteratedDerivWithin j dφ (Icc 0 W) 0) ∧
      (∀ j ≤ 3, ((partialV D)^[j] (fun p => Real.log (Ω p))) (b,0) =
        iteratedDerivWithin j dω (Icc 0 W) 0) ∧
      (∀ j ≤ 4, ((partialV D)^[j] r) (b,0) = iteratedDerivWithin j dr (Icc 0 W) 0) ∧
      (∀ k ∈ Icc (2 : ℕ) 3, ∀ u ∈ Icc a b,
        (∀ j ≤ k, Jφ k j u = ((partialV D)^[j] φ) (u,0)) ∧
        (∀ j ≤ k, Jω k j u = ((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0)) ∧
        (∀ j ≤ k+1, Jr k j u = ((partialV D)^[j] r) (u,0))) ∧
      (let ψ := exteriorPsi dφ (fun j => ((partialV D)^[j] φ) (b,0))
        ∀ w ∈ Icc 0 W,
          |ψ w| ≤ CL*w^3*|b|^(3*(q+1)) ∧
          |derivWithin ψ (Icc 0 W) w| ≤ CL*w^2*|b|^(3*(q+1)) ∧
          |iteratedDerivWithin 2 ψ (Icc 0 W) w| ≤ CL*w*|b|^(3*(q+1)))),
    ∀ (Dmax : Set (ℝ × ℝ)) (Ωout rout φout : ℝ × ℝ → ℝ),
    let K := Icc a b ×ˢ Icc 0 W
    let ψ := characteristicRemainder K φout
    ∀ (_hP52P :
      Dmax = K ∧ IsDoubleNullSolution 2 Λ K Ωout rout φout ∧
      (∀ u ∈ Icc a b, Ωout (u,0) = Ω (u,0) ∧ rout (u,0) = r (u,0) ∧ φout (u,0) = φ (u,0)) ∧
      (∀ w ∈ Icc 0 W, φout (b,w) = dφ w ∧ Real.log (Ωout (b,w)) = dω w ∧ rout (b,w) = dr w) ∧
      (∀ p ∈ K, ∀ i ≤ 1,
        |((partialV K)^[i+1] rout) p-((partialV K)^[i+1] rout) (p.1,0)| ≤
          (1/2 : ℝ)*p.2*|p.1|^(((i : ℝ)+1)*(q+1)+1+δ₁) ∧
        |((partialV K)^[i] (fun p => Real.log (Ωout p))) p-
          ((partialV K)^[i] (fun p => Real.log (Ωout p))) (p.1,0)| ≤
          (1/2 : ℝ)*p.2*|p.1|^((i : ℝ)*(q+1)+δ₂) ∧
        (∫ s in p.1..b, |s| *(partialU K ((partialV K)^[i] ψ) (s,p.2))^2) ≤
          (1/2 : ℝ)*p.2^2*|p.1|^(2*((i : ℝ)+1)*(q+1)) ∧
        ((∫ t in (0 : ℝ)..p.2, (((partialV K)^[i+1] ψ) (p.1,t))^2)+
          ∫ s in p.1..b, ∫ t in (0 : ℝ)..p.2, |s|⁻¹*(((partialV K)^[i+1] ψ) (s,t))^2) ≤
          (1/2 : ℝ)*p.2^2*|p.1|^(2*((i : ℝ)+1)*(q+1))) ∧
      (∀ p ∈ K,
      (2*(max (max C CB) 4))⁻¹*|p.1|^(q+2) ≤ partialV K rout p ∧
      partialV K rout p ≤ 2*(max (max C CB) 4)*|p.1|^(q+2) ∧
      (2*(max (max C CB) 4))⁻¹*|p.1| ≤ rout p ∧ rout p ≤ 2*(max (max C CB) 4)*|p.1| ∧
      (2*(max (max C CB) 4))⁻¹ ≤ -partialU K rout p ∧ -partialU K rout p ≤ 2*(max (max C CB) 4) ∧
      (∀ m ∈ Icc (1 : ℕ) 3, |((partialV K)^[m] rout) p| ≤ CP₀*|p.1|^((m : ℝ)*(q+1)+1)) ∧
      (∀ i ≤ 1, |((partialV K)^[i] rout) p-((partialV K)^[i] rout) (p.1,0)| ≤
        CP₀*p.2*|p.1|^(((i : ℝ)+1)*(q+1)+1)) ∧
      (2*(max (max C CB) 4))⁻¹*|p.1|^q ≤ Ωout p ∧ Ωout p ≤ 2*(max (max C CB) 4)*|p.1|^q ∧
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
      (∀ G ⊆ Dmax ∩ K,
        (∀ p ∈ G, ∀ z ∈ K, p.1 ≤ z.1 → z.2 ≤ p.2 → z ∈ G) →
        (∀ p ∈ G, ∀ i ≤ 1,
        |((partialV K)^[i+1] rout) p-((partialV K)^[i+1] rout) (p.1,0)| ≤
          p.2*|p.1|^(((i : ℝ)+1)*(q+1)+1+δ₁) ∧
        |((partialV K)^[i] (fun p => Real.log (Ωout p))) p-
          ((partialV K)^[i] (fun p => Real.log (Ωout p))) (p.1,0)| ≤
          p.2*|p.1|^((i : ℝ)*(q+1)+δ₂) ∧
        (∫ s in p.1..b, |s| *(partialU K ((partialV K)^[i] ψ) (s,p.2))^2) ≤
          p.2^2*|p.1|^(2*((i : ℝ)+1)*(q+1)) ∧
        ((∫ t in (0 : ℝ)..p.2, (((partialV K)^[i+1] ψ) (p.1,t))^2)+
          ∫ s in p.1..b, ∫ t in (0 : ℝ)..p.2, |s|⁻¹*(((partialV K)^[i+1] ψ) (s,t))^2) ≤
          p.2^2*|p.1|^(2*((i : ℝ)+1)*(q+1))) →
        ∀ p ∈ G,
          (2*(max (max C CB) 4))⁻¹*|b| ≤ rout p ∧ (2*(max (max C CB) 4))⁻¹*|b|^(q+2) ≤ partialV K rout p ∧ Ωout p ≤ 2*(max (max C CB) 4)) ∧
      (∀ i ≤ 1,
        ContinuousOn (exteriorBootstrapQ1 K rout i (q+1) δ₁) Dmax ∧
        ContinuousOn (exteriorBootstrapQ2 K Ωout i (q+1) δ₂) Dmax ∧
        ContinuousOn (exteriorBootstrapQ3 K φout i (q+1) b) Dmax ∧
        ContinuousOn (exteriorBootstrapQ4 K φout i (q+1) b) Dmax) ∧
      (∀ p ∈ Dmax, Icc p.1 b ×ˢ Icc 0 p.2 ⊆ Dmax →
        ∃ C_p ≥ 0, ∀ z ∈ Icc p.1 b ×ˢ Icc 0 p.2, |((partialV K)^[2] ψ) z| ≤ C_p*z.2)),
    ∀ (_hP52PTop : IsDoubleNullSolution 3 Λ K Ωout rout φout ∧ ∀ p ∈ K,
      |((partialV K)^[3] φout) p| ≤ CT₀*|p.1|^(3*(q+1)) ∧
      |((partialV K)^[3] (fun p => Real.log (Ωout p))) p| ≤ CT₀*|p.1|^(3*(q+1)) ∧
      |((partialV K)^[4] rout) p| ≤ CT₀*|p.1|^(4*(q+1)+1) ∧
      |partialU K ((partialV K)^[2] φout) p| ≤ CT₀*|p.1|^(2*(q+1)-1)),
    Dmax = K ∧ IsDoubleNullSolution 3 Λ K Ωout rout φout ∧
    (∀ p ∈ K,
      (2*(max (max C CB) 4))⁻¹*|p.1|^(q+2) ≤ partialV K rout p ∧
      partialV K rout p ≤ 2*(max (max C CB) 4)*|p.1|^(q+2) ∧
      (2*(max (max C CB) 4))⁻¹*|p.1| ≤ rout p ∧ rout p ≤ 2*(max (max C CB) 4)*|p.1| ∧
      (2*(max (max C CB) 4))⁻¹ ≤ -partialU K rout p ∧ -partialU K rout p ≤ 2*(max (max C CB) 4) ∧
      (∀ m ∈ Icc (1 : ℕ) 3, |((partialV K)^[m] rout) p| ≤ CP₀*|p.1|^((m : ℝ)*(q+1)+1)) ∧
      (∀ i ≤ 1, |((partialV K)^[i] rout) p-((partialV K)^[i] rout) (p.1,0)| ≤
        CP₀*p.2*|p.1|^(((i : ℝ)+1)*(q+1)+1)) ∧
      (2*(max (max C CB) 4))⁻¹*|p.1|^q ≤ Ωout p ∧ Ωout p ≤ 2*(max (max C CB) 4)*|p.1|^q ∧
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
      |partialU K φout p| ≤ C₀*|p.1|^(-1 : ℝ)) := by
  dsimp only
  let CH := max (max C CB) 4
  let CS := max (max (max (2*CH) CP) CT) (CB+CP)
  have hCH : 0 < CH := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_max_right _ _)
  have h2CH : 0 < 2*CH := mul_pos (by norm_num) hCH
  have hCPCS : CP ≤ CS := (le_max_right (2*CH) CP).trans
    ((le_max_left _ _).trans (le_max_left _ _))
  have hCTCS : CT ≤ CS := (le_max_right _ _).trans (le_max_left _ _)
  have h2CHCS : 2*CH ≤ CS := (le_max_left (2*CH) CP).trans
    ((le_max_left _ _).trans (le_max_left _ _))
  have hBCS : CB+CP ≤ CS := le_max_right _ _
  have hCS : 0 < CS := hCP.trans_le hCPCS
  have hInv : CS⁻¹ ≤ (2*CH)⁻¹ := (inv_le_inv₀ hCS h2CH).mpr h2CHCS
  refine ⟨U,hU,CP,hCP,CT,hCT,CS,hCS,?_⟩
  intro a b lo W hab hb haU hlo hW hW1 Ω r φ dφ dω dr Jφ Jω Jr hStrip hB hTrans hCorner
    Dmax Ωout rout φout hP52P hTop
  let N := Icc a b ×ˢ Icc lo (0 : ℝ)
  let K := Icc a b ×ˢ Icc (0 : ℝ) W
  have hData := p66App_data_of_full_inputs hn hq hC hab hb hlo hW
    dφ dω dr Jφ Jω Jr hStrip hB hTrans hCorner
  obtain ⟨hDomain,hSol,hBValues,_,_,hPoint,hBS,hN,hLocal⟩ := hP52P
  have hTangential : ∀ u ∈ Icc a b,
      partialU K rout (u,0) = partialU N r (u,0) := by
    intro u hu
    have hNeg := Calc.hasDerivWithinAt_slice_partialU (p := (u,0))
      (show (0 : ℝ) ∈ Icc lo 0 from ⟨hlo.le,le_rfl⟩)
      (hStrip.1.2.2.2.1.differentiableOn (by norm_num) (u,0) ⟨hu,hlo.le,le_rfl⟩)
    have hOut := Calc.hasDerivWithinAt_slice_partialU (p := (u,0))
      (show (0 : ℝ) ∈ Icc 0 W from ⟨le_rfl,hW.le⟩)
      (hTop.1.2.2.2.1.differentiableOn (by norm_num) (u,0) ⟨hu,le_rfl,hW.le⟩)
    have hOut' : HasDerivWithinAt (fun t => r (t,0)) (partialU K rout (u,0)) (Icc a b) u :=
      hOut.congr_of_mem (fun t ht => (hBValues t ht).2.1.symm) hu
    exact (hOut'.derivWithin (uniqueDiffOn_Icc hab u hu)).symm.trans
      (hNeg.derivWithin (uniqueDiffOn_Icc hab u hu))
  have hAsym : ∀ p ∈ K,
      |rout p+p.1/2| ≤ (CB+CP)*|p.1|^(q+2) ∧
      |partialU K rout p+1/2| ≤ (CB+CP)*|p.1|^(q+1) := by
    intro p hp
    have hw : p.2 ≤ 1 := hp.2.2.trans hW1
    obtain ⟨_,hRad,hRu,_⟩ := hB p.1 hp.1
    obtain ⟨_,_,_,_,_,_,_,hDiffR,_,_,_,_,_,_,hDiffU⟩ := hPoint p hp
    have hDiffR := hDiffR 0 (by omega)
    have hDiffU := hDiffU 0 (by omega)
    simp only [Function.iterate_zero,id_eq,Nat.cast_zero,zero_add,one_mul] at hDiffR hDiffU
    have hDiffR' : |rout p-rout (p.1,0)| ≤ CP*|p.1|^(q+2) := by
      calc
        _ ≤ CP*p.2*|p.1|^((q+1)+1) := hDiffR
        _ ≤ CP*1*|p.1|^((q+1)+1) := by gcongr
        _ = CP*|p.1|^(q+2) := by congr 2 <;> ring
    have hDiffU' : |partialU K rout p-partialU K rout (p.1,0)| ≤ CP*|p.1|^(q+1) :=
      hDiffU.trans (mul_le_mul_of_nonneg_right
        (by nlinarith : CP*p.2 ≤ CP) (by positivity))
    have hRad' : |rout (p.1,0)+p.1/2| ≤ CB*|p.1|^(q+2) := by
      rw [(hBValues p.1 hp.1).2.1]
      exact hRad
    have hRu' : |partialU K rout (p.1,0)+1/2| ≤ CB*|p.1|^(q+1) := by
      rw [hTangential p.1 hp.1]
      exact hRu
    constructor
    · calc
        _ = |(rout p-rout (p.1,0))+(rout (p.1,0)+p.1/2)| := by congr 1; ring
        _ ≤ |rout p-rout (p.1,0)|+|rout (p.1,0)+p.1/2| := abs_add_le _ _
        _ ≤ CP*|p.1|^(q+2)+CB*|p.1|^(q+2) := add_le_add hDiffR' hRad'
        _ = _ := by ring
    · calc
        _ = |(partialU K rout p-partialU K rout (p.1,0))+(partialU K rout (p.1,0)+1/2)| := by congr 1; ring
        _ ≤ |partialU K rout p-partialU K rout (p.1,0)|+|partialU K rout (p.1,0)+1/2| := abs_add_le _ _
        _ ≤ CP*|p.1|^(q+1)+CB*|p.1|^(q+1) := add_le_add hDiffU' hRu'
        _ = _ := by ring
  refine ⟨hDomain,hTop.1,hPoint,hTop.2,hAsym,?_⟩
  intro p hp
  obtain ⟨hVl,hVu,hRl,hRu,_,_,hrj,_,hΩl,hΩu,hωj,hφj,hφu,_,_⟩ := hPoint p hp
  obtain ⟨hφ3,hω3,hr4,_⟩ := hTop.2 p hp
  have hAs := hAsym p hp
  refine ⟨hAs.1.trans ?_,hAs.2.trans ?_,?_,hVu.trans ?_,?_,?_,hΩu.trans ?_,?_,?_,hφu.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right hBCS (by positivity)
  · exact mul_le_mul_of_nonneg_right hBCS (by positivity)
  · exact (mul_le_mul_of_nonneg_right hInv (by positivity)).trans hVl
  · exact mul_le_mul_of_nonneg_right h2CHCS (by positivity)
  · intro i hi
    by_cases hi0 : i = 0
    · subst i
      have hrpos : 0 ≤ rout p := (mul_nonneg (inv_nonneg.mpr h2CH.le) (abs_nonneg _)).trans hRl
      simpa only [Function.iterate_zero,id_eq,Nat.cast_zero,zero_mul,zero_add,
        Real.rpow_one,abs_of_nonneg hrpos] using
        hRu.trans (mul_le_mul_of_nonneg_right h2CHCS (abs_nonneg p.1))
    · by_cases hi3 : i ≤ 3
      · exact (hrj i ⟨by omega,hi3⟩).trans (mul_le_mul_of_nonneg_right hCPCS (by positivity))
      · have hi4 : i = 4 := by omega
        subst i
        exact hr4.trans (mul_le_mul_of_nonneg_right hCTCS (by positivity))
  · exact (mul_le_mul_of_nonneg_right hInv (by positivity)).trans hΩl
  · exact mul_le_mul_of_nonneg_right h2CHCS (by positivity)
  · intro j hj
    by_cases hj2 : j ≤ 2
    · exact (hωj j ⟨hj.1,hj2⟩).trans (mul_le_mul_of_nonneg_right hCPCS (by positivity))
    · have hj3 : j = 3 := by have ht := hj.2; omega
      subst j
      exact hω3.trans (mul_le_mul_of_nonneg_right hCTCS (by positivity))
  · intro j hj
    by_cases hj2 : j ≤ 2
    · exact (hφj j ⟨hj.1,hj2⟩).trans (mul_le_mul_of_nonneg_right hCPCS (by positivity))
    · have hj3 : j = 3 := by have ht := hj.2; omega
      subst j
      exact hφ3.trans (mul_le_mul_of_nonneg_right hCTCS (by positivity))
  · exact mul_le_mul_of_nonneg_right hCPCS (by positivity)

end CriticalCollapse.P66ExtB
