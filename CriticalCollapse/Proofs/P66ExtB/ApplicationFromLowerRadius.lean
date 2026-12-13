module

public import CriticalCollapse.Proofs.BnChainA.ExteriorSizeFromStrip
public import CriticalCollapse.Proofs.P66ExtB.AttainedStripLowerRadius

set_option autoImplicit false

@[expose] public section
namespace CriticalCollapse.P66ExtB
open Set B0 Elem NCData B0x287 P51x289 Geom LocRi191 C3xCont212

/-- Graph node P66-APP (P66-BOOTSTRAP L169–185). Use the matched lower
radius trace and STRIP2-G on the same prescribed negative strip to
apply the complete P52P and TOP estimates on the full natural width. -/
theorem p66App_on_source_background_from_lower_radius (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) (C_H : ℝ) (hCH : 1 ≤ C_H)
    {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < Elem.b0c n^2+1) :
    let κ := kappaLN n (b0c n) Λ
    ∃ U_E V_E CE CB : ℝ, 0 < U_E ∧ 0 < V_E ∧ 1 ≤ CE ∧ 0 < CB ∧
    ∃ CS ≥ (1 : ℝ),
    ∃ CP₀ > 0, ∃ CT₀ > 0, ∃ C₀ > 0,
    ∀ (a V₀ ε₀ : ℝ), a < 0 → |a| ≤ U_E → 0 < V₀ →
      V₀ ≤ V_E → 0 < ε₀ →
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
    let F := fun ε v => ∫ t in (0 : ℝ)..v, (2*|Elem.uEps ε|^(Elem.b0c n^2)/γ ε t)^(ε*(2-ε))
    let lo := fun ε => F ε (vneg ε)
    let W := fun ε => F ε V₀
    let V := fun ε => Function.invFunOn (F ε) (oldS ε)
    let dφ := fun ε w => (1-ε)*φ (Elem.uEps ε,V ε w)
    let dω := fun ε w => -ε*(Elem.b0c n^2)*(2-ε)*Real.log |Elem.uEps ε|+Real.log (Ω (Elem.uEps ε,V ε w))
    let dr := fun ε w => r (Elem.uEps ε,V ε w)
    ∃ Ωε rε φε : ℝ → ℝ × ℝ → ℝ,
    (∀ ε ∈ Ioo 0 ε₁, a < Elem.uEps ε →
      IsDoubleNullSolution 3 Λ (Icc a (Elem.uEps ε) ×ˢ Icc (lo ε) 0) (Ωε ε) (rε ε) (φε ε) ∧
      ∀ w ∈ Icc (lo ε) 0, φε ε (Elem.uEps ε,w) = dφ ε w ∧
        Real.log (Ωε ε (Elem.uEps ε,w)) = dω ε w ∧ rε ε (Elem.uEps ε,w) = dr ε w) ∧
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
      (2*(max (max CS CB) 4))⁻¹*|p.1|^((Elem.b0c n^2)+2) ≤ partialV K rout p ∧
      partialV K rout p ≤ 2*(max (max CS CB) 4)*|p.1|^((Elem.b0c n^2)+2) ∧
      (2*(max (max CS CB) 4))⁻¹*|p.1| ≤ rout p ∧ rout p ≤ 2*(max (max CS CB) 4)*|p.1| ∧
      (2*(max (max CS CB) 4))⁻¹ ≤ -partialU K rout p ∧ -partialU K rout p ≤ 2*(max (max CS CB) 4) ∧
      (∀ m ∈ Icc (1 : ℕ) 3, |((partialV K)^[m] rout) p| ≤ CP₀*|p.1|^((m : ℝ)*((Elem.b0c n^2)+1)+1)) ∧
      (∀ i ≤ 1, |((partialV K)^[i] rout) p-((partialV K)^[i] rout) (p.1,0)| ≤
        CP₀*p.2*|p.1|^(((i : ℝ)+1)*((Elem.b0c n^2)+1)+1)) ∧
      (2*(max (max CS CB) 4))⁻¹*|p.1|^(Elem.b0c n^2) ≤ Ωout p ∧ Ωout p ≤ 2*(max (max CS CB) 4)*|p.1|^(Elem.b0c n^2) ∧
      (∀ j ∈ Icc (1 : ℕ) 2, |((partialV K)^[j] (fun p => Real.log (Ωout p))) p| ≤
        CP₀*|p.1|^((j : ℝ)*((Elem.b0c n^2)+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 2, |((partialV K)^[j] φout) p| ≤ CP₀*|p.1|^((j : ℝ)*((Elem.b0c n^2)+1))) ∧
      |partialU K φout p| ≤ CP₀*|p.1|^(-1 : ℝ) ∧
      (∀ i ≤ 1,
        |partialU K ((partialV K)^[i] φout) p-partialU K ((partialV K)^[i] φout) (p.1,0)| ≤
          CP₀*p.2*|p.1|^(((i : ℝ)+1)*((Elem.b0c n^2)+1)-1)) ∧
      (∀ i ≤ 1,
        |partialU K ((partialV K)^[i] rout) p-partialU K ((partialV K)^[i] rout) (p.1,0)| ≤
          CP₀*p.2*|p.1|^(((i : ℝ)+1)*((Elem.b0c n^2)+1)))) ∧
    (∀ p ∈ K,
      |((partialV K)^[3] φout) p| ≤ CT₀*|p.1|^(3*((Elem.b0c n^2)+1)) ∧
      |((partialV K)^[3] (fun p => Real.log (Ωout p))) p| ≤ CT₀*|p.1|^(3*((Elem.b0c n^2)+1)) ∧
      |((partialV K)^[4] rout) p| ≤ CT₀*|p.1|^(4*((Elem.b0c n^2)+1)+1) ∧
      |partialU K ((partialV K)^[2] φout) p| ≤ CT₀*|p.1|^(2*((Elem.b0c n^2)+1)-1)) ∧
    (∀ p ∈ K,
      |rout p+p.1/2| ≤ (CB+CP₀)*|p.1|^((Elem.b0c n^2)+2) ∧
      |partialU K rout p+1/2| ≤ (CB+CP₀)*|p.1|^((Elem.b0c n^2)+1)) ∧
    (∀ p ∈ K,
      |rout p+p.1/2| ≤ C₀*|p.1|^((Elem.b0c n^2)+2) ∧
      |partialU K rout p+1/2| ≤ C₀*|p.1|^((Elem.b0c n^2)+1) ∧
      C₀⁻¹*|p.1|^((Elem.b0c n^2)+2) ≤ partialV K rout p ∧ partialV K rout p ≤ C₀*|p.1|^((Elem.b0c n^2)+2) ∧
      (∀ i ≤ 4, |((partialV K)^[i] rout) p| ≤ C₀*|p.1|^((i : ℝ)*((Elem.b0c n^2)+1)+1)) ∧
      C₀⁻¹*|p.1|^(Elem.b0c n^2) ≤ Ωout p ∧ Ωout p ≤ C₀*|p.1|^(Elem.b0c n^2) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV K)^[j] (fun p => Real.log (Ωout p))) p| ≤ C₀*|p.1|^((j : ℝ)*((Elem.b0c n^2)+1))) ∧
      (∀ j ∈ Icc (1 : ℕ) 3,
        |((partialV K)^[j] φout) p| ≤ C₀*|p.1|^((j : ℝ)*((Elem.b0c n^2)+1))) ∧
      |partialU K φout p| ≤ C₀*|p.1|^(-1 : ℝ)) ∧
    let c := fun j u => ((partialV Dmax)^[j] φout) (u,0)
    let ψ := fun p => φout p-Ren227.taylorVPart 2 c 0 p
    IsDoubleNullSolution 2 Λ K Ωout rout φout ∧
    (∀ p ∈ K, 0 < Ωout p ∧ 0 < rout p) ∧
    (∀ p ∈ Dmax, ∀ i ≤ 2-1,
      |((partialV Dmax)^[i+1] rout) p-((partialV Dmax)^[i+1] rout) (p.1,0)| ≤
        (1/2)*p.2*|p.1|^(((i:ℝ)+1)*((Elem.b0c n^2)+1)+1+δ₁) ∧
      |((partialV Dmax)^[i] (fun p => Real.log (Ωout p))) p-
        ((partialV Dmax)^[i] (fun p => Real.log (Ωout p))) (p.1,0)| ≤
        (1/2)*p.2*|p.1|^((i:ℝ)*((Elem.b0c n^2)+1)+δ₂) ∧
      P5a288.exteriorFluxU Dmax ψ b i p ≤ (1/2)*p.2^2*|p.1|^(2*((i:ℝ)+1)*((Elem.b0c n^2)+1)) ∧
      P5a288.exteriorEnergyV Dmax ψ b i p ≤ (1/2)*p.2^2*|p.1|^(2*((i:ℝ)+1)*((Elem.b0c n^2)+1))) ∧
    (∀ G : Set (ℝ × ℝ), IsBPast K G → G ⊆ Dmax →
      (∀ p ∈ G, ∀ i ≤ 2-1,
        |((partialV Dmax)^[i+1] rout) p-((partialV Dmax)^[i+1] rout) (p.1,0)| ≤
          p.2*|p.1|^(((i:ℝ)+1)*((Elem.b0c n^2)+1)+1+δ₁) ∧
        |((partialV Dmax)^[i] (fun p => Real.log (Ωout p))) p-
          ((partialV Dmax)^[i] (fun p => Real.log (Ωout p))) (p.1,0)| ≤
          p.2*|p.1|^((i:ℝ)*((Elem.b0c n^2)+1)+δ₂) ∧
        P5a288.exteriorFluxU Dmax ψ b i p ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*((Elem.b0c n^2)+1)) ∧
        P5a288.exteriorEnergyV Dmax ψ b i p ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*((Elem.b0c n^2)+1))) →
      ∀ p ∈ G, (2*(max (max CS CB) 4))⁻¹*|b| ≤ rout p ∧
        (2*(max (max CS CB) 4))⁻¹*|b|^(((Elem.b0c n^2)+1)+1) ≤ partialV Dmax rout p ∧ Ωout p ≤ 2*(max (max CS CB) 4)) ∧
    (∀ i ≤ 2-1,
      ContinuousOn (P5a288.exteriorQ1 Dmax Dmax rout rout ((Elem.b0c n^2)+1) δ₁ i) Dmax ∧
      ContinuousOn (P5a288.exteriorQ2 Dmax Dmax Ωout Ωout ((Elem.b0c n^2)+1) δ₂ i) Dmax ∧
      ContinuousOn (P5a288.exteriorQ3 Dmax ψ b ((Elem.b0c n^2)+1) i) Dmax ∧
      ContinuousOn (P5a288.exteriorQ4 Dmax ψ b ((Elem.b0c n^2)+1) i) Dmax) ∧
    (∀ p ∈ Dmax, ∃ M : ℝ, 0 < M ∧
      ∀ z ∈ Icc p.1 b ×ˢ Icc 0 p.2, |((partialV Dmax)^[2] ψ) z| ≤ M*z.2) ∧
    EqOn Ωout (fun p => Real.exp (rectangleDatum b XB XL p).2.1) (dataR a b 0 (W ε)) ∧
    EqOn rout (fun p => (rectangleDatum b XB XL p).1) (dataR a b 0 (W ε)) ∧
    EqOn φout (fun p => (rectangleDatum b XB XL p).2.2) (dataR a b 0 (W ε)) := by
  intro κ
  let q := b0c n^2
  have hnPos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hκ : 0 < κ := by
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  let ηs : ℝ := 1/(4*(n : ℝ))
  have hηs : 0 < ηs := div_pos one_pos (mul_pos (by norm_num) hnPos)
  obtain ⟨US,hUS,VS,hVS,CS,hCS,A₀,hA₀,K_W,hKW,hStrip⟩ :=
    p66_attainedStrip_with_lower_radius_on_source_background n hn Λ hΛ C_H hCH ηs hηs le_rfl
  let CR := A₀*(4 : ℝ)^q
  let Bwidth := K_W^(2*(n : ℝ))
  have hBW : 0 ≤ Bwidth := Real.rpow_nonneg (zero_le_one.trans hKW) _
  obtain ⟨UA,VA,CE,CB,hUA,hVA,hCE,hCB,CP,hCP,CT,hCT,C,hC,hApplication⟩ :=
    p66App_size_from_incoming_strip_data n hn Λ hΛ C_H hCH (q := q)
      (CR := CR) (Bwidth := Bwidth) rfl hCS hBW hδ₁ hδ₁₂ hδ₂
  let κJ := 128*(max (max CE (4/κ)) 1)^2
  have hκJ : 0 < κJ := mul_pos (by norm_num) (sq_pos_of_pos (zero_lt_one.trans_le (le_max_right _ _)))
  refine ⟨min US UA,min VS (min VA κJ⁻¹),CE,CB,lt_min hUS hUA,
    lt_min hVS (lt_min hVA (inv_pos.mpr hκJ)),hCE,hCB,CS,hCS,CP,hCP,CT,hCT,C,hC,?_⟩
  intro a V₀ ε₀ ha haU hV₀ hV₀E hε₀ Ω r φ hSol B F₀ hΩ hr hφ
  obtain ⟨e,he,hSource⟩ := hStrip a V₀ ha (haU.trans (min_le_left _ _))
    hV₀ (hV₀E.trans (min_le_left _ _)) Ω r φ hSol B F₀ hΩ hr hφ
  obtain ⟨ε₁,hε₁,hε₁Max,hA⟩ := hApplication a V₀ (min 1 (min e ε₀)) ha
    (haU.trans (min_le_right _ _)) hV₀
    (hV₀E.trans ((min_le_right _ _).trans (min_le_left _ _)))
    (hV₀E.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (lt_min one_pos (lt_min he hε₀)) Ω r φ hSol B F₀ hΩ hr hφ
  refine ⟨ε₁,hε₁,hε₁Max.trans ((min_le_right _ _).trans (min_le_right _ _)),?_⟩
  intro vneg oldS γ F lo W V dφ dω dr
  have hData (ε : ℝ) (hε : ε ∈ Ioo 0 ε₁) (hab : a < Elem.uEps ε) :=
    hSource ε ⟨hε.1,hε.2.trans_le (hε₁Max.trans ((min_le_right _ _).trans (min_le_left _ _)))⟩ hab
  choose! Ωε rε φε rBelow hFields using hData
  refine ⟨Ωε,rε,φε,?_,hA Ωε rε φε ?_ ?_⟩
  · intro ε hε hab
    obtain ⟨_,_,hs,_,_,_,hout,_,_,_,_⟩ := hFields ε hε hab
    exact ⟨hs,fun w hw => ⟨(hout w hw).2.1,(hout w hw).2.2,(hout w hw).1⟩⟩
  · intro ε hε hab
    obtain ⟨_,_,hs,_,_,_,hout,hrows,_,_,_⟩ := hFields ε hε hab
    exact ⟨hs,fun w hw => ⟨(hout w hw).2.1,(hout w hw).2.2,(hout w hw).1⟩,hrows⟩
  · intro ε hε hab b S
    obtain ⟨hlo,_,hs,_,_,_,_,_,hSmall,hWidth,hLower⟩ := hFields ε hε hab
    have hε1 : ε ∈ Ioc (0 : ℝ) 1 := ⟨hε.1,hε.2.le.trans (hε₁Max.trans (min_le_left _ _))⟩
    have hq : 0 ≤ q := sq_nonneg _
    change lo ε < 0 at hlo
    change |lo ε| ≤ K_W*|b|^((q+2)/(2*(n : ℝ))) at hWidth
    have hWeighted : |lo ε|^(2*(n : ℝ)-1+1) ≤ Bwidth*|b|^(q+2) := by
      rw [abs_of_neg hlo]
      exact P66ExtA.incomingRadius_integrated_width hn hlo (zero_le_one.trans hKW)
        (abs_nonneg _) hWidth
    refine ⟨hSmall,hWeighted,?_⟩
    intro u hu
    obtain ⟨hValue,hRadius,hDeriv⟩ := hLower u hu
    have hNeg := hu.2.trans_lt (uEps_neg hε.1)
    have hSlice := Calc.hasDerivWithinAt_slice_partialU
      (show lo ε ∈ Icc (lo ε) (0 : ℝ) from ⟨le_rfl,hlo.le⟩)
      (hs.2.2.2.1.differentiableOn (by norm_num) (u,lo ε) ⟨hu,le_rfl,hlo.le⟩)
    have hEq : derivWithin (rBelow ε) (Icc a b) u = partialU S (rε ε) (u,lo ε) :=
      ((hSlice.congr (fun s hs => (hLower s hs).1.symm) hValue.symm).derivWithin
        (uniqueDiffOn_Icc hab u hu))
    refine ⟨?_,?_⟩
    · change |rε ε (u,lo ε)-|u|/2| ≤ CR*|u|^(q+2)
      change rε ε (u,lo ε) = rBelow ε u at hValue
      have hRadiusExpr : rBelow ε u-|u|/2 = rBelow ε u+u/2 := by
        rw [abs_of_neg hNeg]
        ring
      rw [hValue,hRadiusExpr]
      exact hRadius.trans ((mul_le_mul_of_nonneg_left
        (P66ExtA.incomingRadius_perturbed_weight hε1 hq hu.2) hA₀.le).trans_eq (by dsimp [CR]; ring))
    · change |partialU S (rε ε) (u,lo ε)+1/2| ≤ CR*|u|^(2 : ℕ)
      rw [← hEq]
      simpa only [← Real.rpow_two] using hDeriv.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hA₀.le (Real.one_le_rpow (by norm_num) hq))
        (Real.rpow_nonneg (abs_nonneg _) _))

end CriticalCollapse.P66ExtB
