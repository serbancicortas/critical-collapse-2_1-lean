module

public import CriticalCollapse.Proofs.P66ExtA.LandedBootstrap
public import CriticalCollapse.Proofs.P66ExtA.SizeUniform
public import CriticalCollapse.Proofs.ExtOwnerD.CompleteTop

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set Geom LocRi191 C3xCont212
set_option autoImplicit false

/-- Graph nodes P:exterior-region-epsilon-proposition#generalized-aux-bootstrap
and #extra-commutation-c3 (P66-BOOTSTRAP §§1.3–1.4,2.12; TeX L2795–2808):
apply the landed P52P and TOP proofs to one and the same maximal
backward development. Retain every E/A/P/BS3/N clause, every attained
edge datum, class-three regularity, all four TOP bounds and all printed
size rows directly. All constants and the single common threshold
precede endpoints, data, widths and epsilon. The complete source B/L
instance condition, cone conclusion and B conclusion remain explicit
actual-family obligations. No named P52P, TOP or application premise is
assumed. In particular, the class-three solution is constructed by the
landed continuation theorem rather than included in a TOP hypothesis. -/
theorem exteriorRegionEpsilonProposition_fullApplication_from_landed_p52p
    {q Λ CH CB CL κ K CE δ₁ δ₂ : ℝ}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hCH : 1 ≤ CH) (hCB : 0 ≤ CB) (hCL : 1 ≤ CL)
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < q+1) :
    ∃ CP CT U C : ℝ, 0 < CP ∧ 0 < CT ∧ 0 < U ∧ U ≤ 1 ∧ 0 < C ∧
    ∀ (a ε₀ : ℝ) (b W : ℝ → ℝ) (XB XL : ℝ → ℝ → ℝ × ℝ × ℝ),
    let Rect := fun ε => exteriorRectangle a (b ε) (W ε)
    let Dev := fun ε => BackwardDevelopment 2 Λ (Rect ε) (dataR a (b ε) 0 (W ε)) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum (b ε) (XB ε) (XL ε) p).2.1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).2.2)
    |a| ≤ U → 0 < ε₀ →
    (∀ ε ∈ Ioo 0 ε₀, b ε < 0 ∧ W ε ≤ 1) →
    (∀ ε ∈ Ioo 0 ε₀, RectangleData 3 a (b ε) 0 (W ε) (XB ε) (XL ε)) →
    ∀ (_hInstanceData : ∀ ε ∈ Ioo 0 ε₀, ∀ m : Dev ε, IsMaximalBackwardDevelopment m →
      let D := m.domain
      let Ω := m.lapse
      let r := m.radius
      let φ := m.scalar
      let c := fun j u => ((partialV D)^[j] φ) (u,0)
      let ψ := fun p => φ p-Ren227.taylorVPart 2 c 0 p
    (∀ u ∈ Icc a (b ε),
      |partialU D φ (u,0)| ≤ CH*|u|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] φ) (u,0)| ≤ CH*|u|^((j:ℝ)*(q+1))) ∧
      (CH⁻¹*|u| ≤ r (u,0) ∧ r (u,0) ≤ CH*|u|) ∧
      (CH⁻¹ ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ CH) ∧
      (CH⁻¹*|u|^((q+1)+1) ≤ partialV D r (u,0) ∧ partialV D r (u,0) ≤ CH*|u|^((q+1)+1)) ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ 2+1 → |((partialV D)^[i] r) (u,0)| ≤ CH*|u|^((i:ℝ)*(q+1)+1)) ∧
      (CH⁻¹*|u|^((q+1)-1) ≤ Ω (u,0) ∧ Ω (u,0) ≤ CH*|u|^((q+1)-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0)| ≤ CH*|u|^((j:ℝ)*(q+1)))) ∧
    (∀ V ∈ Icc 0 (W ε), ∀ j : ℕ, 1 ≤ j → j ≤ 2 →
      |((partialV D)^[j] ψ) (b ε,V)| ≤ CL*V^(2+1-j)*|b ε|^(((2:ℝ)+1)*(q+1))) ∧
    (∀ V ∈ Icc 0 (W ε), ∀ i ≤ 2-1,
      |((partialV D)^[i] (fun p => Real.log (Ω p))) (b ε,V)-
        ((partialV D)^[i] (fun p => Real.log (Ω p))) (b ε,0)| ≤ CL*V*|b ε|^(((i:ℝ)+1)*(q+1))) ∧
    (∀ V ∈ Icc 0 (W ε), ∀ i ≤ 2-1,
      |((partialV D)^[i+1] r) (b ε,V)-((partialV D)^[i+1] r) (b ε,0)| ≤
        CL*V*|b ε|^(((i:ℝ)+2)*(q+1)+1)) ∧
    (∀ V ∈ Icc 0 (W ε), |((partialV D)^[2] (fun p => Real.log (Ω p))) (b ε,V)| ≤ CL*|b ε|^((2:ℝ)*(q+1))))
    (_hConeData : ∀ ε ∈ Ioo 0 ε₀,
      let I := Icc (0 : ℝ) (W ε)
      let rL := fun w => (XL ε w).1
      let ωL := fun w => (XL ε w).2.1
      let φL := fun w => (XL ε w).2.2
      let ψ := exteriorPsi φL (fun j => iteratedDerivWithin j φL I 0)
      ContDiffOn ℝ 3 φL I ∧ ContDiffOn ℝ 3 ωL I ∧ ContDiffOn ℝ 4 rL I ∧
      ∀ w ∈ I,
        (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j φL I w| ≤ CL*|b ε|^((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j ωL I w| ≤ CL*|b ε|^((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3, |iteratedDerivWithin j rL I w| ≤ CL*|b ε|^((j : ℝ)*(q+1)+1)) ∧
        (κ/4)/K*|b ε|^((q+1)+1) ≤ derivWithin rL I w ∧
        derivWithin rL I w ≤ K*CE*|b ε|^((q+1)+1) ∧
        iteratedDerivWithin 2 rL I w =
          derivWithin ωL I w*derivWithin rL I w-rL w*(derivWithin φL I w)^2 ∧
        (|ψ w| ≤ CL*w^3*|b ε|^(3*(q+1)) ∧
          |derivWithin ψ I w| ≤ CL*w^2*|b ε|^(3*(q+1)) ∧
          |iteratedDerivWithin 2 ψ I w| ≤ CL*w*|b ε|^(3*(q+1))) ∧
        (∀ j ≤ 1,
          |iteratedDerivWithin j ωL I w-iteratedDerivWithin j ωL I 0| ≤
            CL*w*|b ε|^(((j : ℝ)+1)*(q+1))) ∧
        (∀ i ≤ 1,
          |iteratedDerivWithin (i+1) rL I w-iteratedDerivWithin (i+1) rL I 0| ≤
            CL*w*|b ε|^(((i : ℝ)+2)*(q+1)+1)))
    (_hP66B : ∀ ε ∈ Ioo 0 ε₀, ∀ d : Dev ε,
      IsMaximalBackwardDevelopment d → d.domain = Rect ε →
      ∀ u ∈ Icc a (b ε),
      |partialU (Rect ε) d.scalar (u,0)| ≤ CB * |u| ^ (-1 : ℝ) ∧
      |partialU (Rect ε) d.radius (u,0) + 1/2| ≤ CB * |u| ^ (q+1) ∧
      |d.radius (u,0) + u/2| ≤ CB * |u| ^ (q+2) ∧
      (CB * |a| ^ (q+1) ≤ 1/4 →
        |u|/4 ≤ d.radius (u,0) ∧ d.radius (u,0) ≤ 3*|u|/4 ∧
        1/4 ≤ -partialU (Rect ε) d.radius (u,0) ∧
        -partialU (Rect ε) d.radius (u,0) ≤ 3/4)),
    ∀ ε ∈ Ioo 0 ε₀,
      let K := Rect ε
      ∃ d : Dev ε,
      let D := d.domain
      let Ω := d.lapse
      let r := d.radius
      let φ := d.scalar
      let c := fun j u => ((partialV D)^[j] φ) (u,0)
      let ψ := fun p => φ p-Ren227.taylorVPart 2 c 0 p
      (    (IsMaximalBackwardDevelopment d ∧ D=kR a (b ε) 0 (W ε) ∧
        IsDoubleNullSolution 2 Λ (kR a (b ε) 0 (W ε)) Ω r φ ∧
        ∀ p ∈ kR a (b ε) 0 (W ε), 0 < Ω p) ∧
      (∀ p ∈ D, ∀ i ≤ 2-1,
        |((partialV D)^[i+1] r) p-((partialV D)^[i+1] r) (p.1,0)| ≤
          (1/2)*p.2*|p.1|^(((i:ℝ)+1)*(q+1)+1+δ₁) ∧
        |((partialV D)^[i] (fun p => Real.log (Ω p))) p-((partialV D)^[i] (fun p => Real.log (Ω p))) (p.1,0)| ≤
          (1/2)*p.2*|p.1|^((i:ℝ)*(q+1)+δ₂) ∧
        P5a288.exteriorFluxU D ψ (b ε) i p ≤ (1/2)*p.2^2*|p.1|^(2*((i:ℝ)+1)*(q+1)) ∧
        P5a288.exteriorEnergyV D ψ (b ε) i p ≤ (1/2)*p.2^2*|p.1|^(2*((i:ℝ)+1)*(q+1))) ∧
      (∀ p ∈ D,
        ((2*CH)⁻¹*|p.1|^((q+1)+1) ≤ partialV D r p ∧
          partialV D r p ≤ 2*CH*|p.1|^((q+1)+1)) ∧
        ((2*CH)⁻¹*|p.1| ≤ r p ∧ r p ≤ 2*CH*|p.1|) ∧
        ((2*CH)⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ 2*CH) ∧
        (∀ m : ℕ, 1 ≤ m → m ≤ 2+1 → |((partialV D)^[m] r) p| ≤ CP*|p.1|^((m:ℝ)*(q+1)+1)) ∧
        (∀ i ≤ 2-1, |((partialV D)^[i] r) p-((partialV D)^[i] r) (p.1,0)| ≤
          CP*p.2*|p.1|^(((i:ℝ)+1)*(q+1)+1)) ∧
        ((2*CH)⁻¹*|p.1|^((q+1)-1) ≤ Ω p ∧ Ω p ≤ 2*CH*|p.1|^((q+1)-1)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] (fun p => Real.log (Ω p))) p| ≤ CP*|p.1|^((j:ℝ)*(q+1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] φ) p| ≤ CP*|p.1|^((j:ℝ)*(q+1))) ∧
        |partialU D φ p| ≤ CP*|p.1|⁻¹ ∧
        (∀ i ≤ 2-1, |partialU D ((partialV D)^[i] φ) p-
            partialU D ((partialV D)^[i] φ) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*(q+1)-1)) ∧
        (∀ i ≤ 2-1, |partialU D ((partialV D)^[i] r) p-
            partialU D ((partialV D)^[i] r) (p.1,0)| ≤ CP*p.2*|p.1|^(((i:ℝ)+1)*(q+1)))) ∧
      (∀ G : Set (ℝ × ℝ), IsBPast (kR a (b ε) 0 (W ε)) G → G ⊆ D →
        (∀ p ∈ G, ∀ i ≤ 2-1,
          |((partialV D)^[i+1] r) p-((partialV D)^[i+1] r) (p.1,0)| ≤
            p.2*|p.1|^(((i:ℝ)+1)*(q+1)+1+δ₁) ∧
          |((partialV D)^[i] (fun p => Real.log (Ω p))) p-((partialV D)^[i] (fun p => Real.log (Ω p))) (p.1,0)| ≤
            p.2*|p.1|^((i:ℝ)*(q+1)+δ₂) ∧
          P5a288.exteriorFluxU D ψ (b ε) i p ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*(q+1)) ∧
          P5a288.exteriorEnergyV D ψ (b ε) i p ≤ p.2^2*|p.1|^(2*((i:ℝ)+1)*(q+1))) →
        ∀ p ∈ G, (2*CH)⁻¹*|b ε| ≤ r p ∧
          (2*CH)⁻¹*|b ε|^((q+1)+1) ≤ partialV D r p ∧ Ω p ≤ 2*CH) ∧
      (∀ i ≤ 2-1,
        ContinuousOn (P5a288.exteriorQ1 D D r r (q+1) δ₁ i) D ∧
        ContinuousOn (P5a288.exteriorQ2 D D Ω Ω (q+1) δ₂ i) D ∧
        ContinuousOn (P5a288.exteriorQ3 D ψ (b ε) (q+1) i) D ∧
        ContinuousOn (P5a288.exteriorQ4 D ψ (b ε) (q+1) i) D) ∧
      (∀ p ∈ D, ∃ C : ℝ, 0 < C ∧
        ∀ q ∈ Icc p.1 (b ε) ×ˢ Icc 0 p.2, |((partialV D)^[2] ψ) q| ≤ C*q.2)) ∧
      EqOn Ω (fun p => Real.exp (rectangleDatum (b ε) (XB ε) (XL ε) p).2.1) (dataR a (b ε) 0 (W ε)) ∧
      EqOn r (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).1) (dataR a (b ε) 0 (W ε)) ∧
      EqOn φ (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).2.2) (dataR a (b ε) 0 (W ε)) ∧
      (∀ p ∈ kR a (b ε) 0 (W ε), 0 < r p) ∧
      (IsDoubleNullSolution 3 Λ K d.lapse d.radius d.scalar ∧
      ∀ p ∈ K,
        |((partialV K)^[3] d.scalar) p| ≤ CT*|p.1|^(3*(q+1)) ∧
        |((partialV K)^[3] (fun p => Real.log (d.lapse p))) p| ≤ CT*|p.1|^(3*(q+1)) ∧
        |((partialV K)^[4] d.radius) p| ≤ CT*|p.1|^(4*(q+1)+1) ∧
        |partialU K ((partialV K)^[2] d.scalar) p| ≤ CT*|p.1|^(2*(q+1)-1)) ∧
      IsDoubleNullSolution 3 Λ K d.lapse d.radius d.scalar ∧
      ∀ p ∈ K,
        |d.radius p + p.1/2| ≤ C * |p.1| ^ (q+2) ∧
        |partialU K d.radius p + 1/2| ≤ C * |p.1| ^ (q+1) ∧
        C⁻¹ * |p.1| ^ (q+2) ≤ partialV K d.radius p ∧
        partialV K d.radius p ≤ C * |p.1| ^ (q+2) ∧
        (∀ i ≤ 4, |((partialV K)^[i] d.radius) p| ≤
          C * |p.1| ^ ((i : ℝ)*(q+1)+1)) ∧
        C⁻¹ * |p.1| ^ q ≤ d.lapse p ∧ d.lapse p ≤ C * |p.1| ^ q ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV K)^[j] (fun p => Real.log (d.lapse p))) p| ≤
            C * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |((partialV K)^[j] d.scalar) p| ≤
            C * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        |partialU K d.scalar p| ≤ C * |p.1| ^ (-1 : ℝ) := by
  obtain ⟨CP,UP,hCP,hUP,hUP1,hBootstrap⟩ :=
    exteriorRegionEpsilonProposition_generalizedAuxBootstrap_from_landed_p52p
      Λ (q+1) δ₁ δ₂ CH CL hΛ (by linarith) hδ₁ hδ₁₂ hδ₂ hCH hCL
  obtain ⟨CT,UT,hCT,hUT,hUT1,hTop⟩ := ExtOwnerD.p52pTop
    Λ (q+1) δ₁ δ₂ CH CL hΛ (by linarith) hδ₁ hδ₁₂ hδ₂ hCH hCL
  obtain ⟨C,hC,hSize⟩ := exteriorSize_uniform_of_inputs
    (q := q) (Λ := Λ) (by linarith : 0 < CH) hCP.le hCT.le hCB
  refine ⟨CP,CT,min UP UT,C,hCP,hCT,lt_min hUP hUT,
    (min_le_left UP UT).trans hUP1,hC,?_⟩
  intro a ε₀ b W XB XL
  dsimp only
  intro haU hε₀ hGeom hData hInputs hCone hB ε hε
  have hd := hData ε hε
  have hd2 : RectangleData 2 a (b ε) 0 (W ε) (XB ε) (XL ε) :=
    { hd with
      order := by omega
      bottom := hd.bottom.of_le (by norm_num)
      left := hd.left.of_le (by norm_num)
      radius_bottom := hd.radius_bottom.of_le (by norm_num)
      radius_left := hd.radius_left.of_le (by norm_num) }
  obtain ⟨d,hAll,hΩdata,hrdata,hφdata,hpos⟩ :=
    hBootstrap a (b ε) (W ε) (XB ε) (XL ε) hd2 (hGeom ε hε).1
      (haU.trans (min_le_left UP UT)) (hGeom ε hε).2 (hInputs ε hε)
  have hfull := hAll.1.2.1
  have hL4 : ∀ V ∈ Icc 0 (W ε),
      |iteratedDerivWithin 3 (fun V => (XL ε V).2.2) (Icc 0 (W ε)) V| ≤ CL*|b ε|^(3*(q+1)) ∧
      |iteratedDerivWithin 3 (fun V => (XL ε V).2.1) (Icc 0 (W ε)) V| ≤ CL*|b ε|^(3*(q+1)) := by
    intro V hV
    have hc := (hCone ε hε).2.2.2 V hV
    exact ⟨hc.1 3 ⟨by omega,by omega⟩,hc.2.1 3 ⟨by omega,by omega⟩⟩
  obtain ⟨hBI,hL1,hL2,hL3,hL5⟩ := hInputs ε hε d hAll.1.1
  have hT := hTop a (b ε) (W ε) (XB ε) (XL ε) (hGeom ε hε).1 hd d hAll.1.1
    (haU.trans (min_le_right UP UT)) (hGeom ε hε).2 hBI hL1 hL2 hL3 hL5 hL4
  have hTAmbient :
      IsDoubleNullSolution 3 Λ (exteriorRectangle a (b ε) (W ε)) d.lapse d.radius d.scalar ∧
      ∀ p ∈ exteriorRectangle a (b ε) (W ε),
        |((partialV (exteriorRectangle a (b ε) (W ε)))^[3] d.scalar) p| ≤ CT*|p.1|^(3*(q+1)) ∧
        |((partialV (exteriorRectangle a (b ε) (W ε)))^[3] (fun p => Real.log (d.lapse p))) p| ≤ CT*|p.1|^(3*(q+1)) ∧
        |((partialV (exteriorRectangle a (b ε) (W ε)))^[4] d.radius) p| ≤ CT*|p.1|^(4*(q+1)+1) ∧
        |partialU (exteriorRectangle a (b ε) (W ε)) ((partialV (exteriorRectangle a (b ε) (W ε)))^[2] d.scalar) p| ≤ CT*|p.1|^(2*(q+1)-1) := by
    refine ⟨hT.1,?_⟩
    intro p hp
    have ht := hT.2 p hp
    have hm := Cm232.mixedV_eq_partialU (uniqueDiffOn_Icc hd.u_lt) hT.1.2.1
      (n := 2) hT.1.2.2.2.2.1 hp
    have hm' : Cm232.mixedV (Icc a (b ε)) (kR a (b ε) 0 (W ε)) 2 d.scalar p =
        partialU (exteriorRectangle a (b ε) (W ε))
          ((partialV (exteriorRectangle a (b ε) (W ε)))^[2] d.scalar) p := hm
    exact ⟨ht.1,ht.2.1,ht.2.2.1,by simpa only [hm'] using ht.2.2.2⟩
  have hLower :
      IsDoubleNullSolution 2 Λ (exteriorRectangle a (b ε) (W ε)) d.lapse d.radius d.scalar ∧
      ∀ p ∈ exteriorRectangle a (b ε) (W ε),
        (2 * CH)⁻¹ * |p.1| ^ (q+2) ≤ partialV (exteriorRectangle a (b ε) (W ε)) d.radius p ∧
        partialV (exteriorRectangle a (b ε) (W ε)) d.radius p ≤ 2 * CH * |p.1| ^ (q+2) ∧
        (2 * CH)⁻¹ * |p.1| ≤ d.radius p ∧ d.radius p ≤ 2 * CH * |p.1| ∧
        (2 * CH)⁻¹ ≤ -partialU (exteriorRectangle a (b ε) (W ε)) d.radius p ∧
        -partialU (exteriorRectangle a (b ε) (W ε)) d.radius p ≤ 2 * CH ∧
        (∀ m ∈ Icc (1 : ℕ) 3,
          |((partialV (exteriorRectangle a (b ε) (W ε)))^[m] d.radius) p| ≤
            CP * |p.1| ^ ((m : ℝ)*(q+1)+1)) ∧
        (∀ i ≤ 1,
          |((partialV (exteriorRectangle a (b ε) (W ε)))^[i] d.radius) p -
            ((partialV (exteriorRectangle a (b ε) (W ε)))^[i] d.radius) (p.1,0)| ≤
              CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)+1)) ∧
        (2 * CH)⁻¹ * |p.1| ^ q ≤ d.lapse p ∧ d.lapse p ≤ 2 * CH * |p.1| ^ q ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |((partialV (exteriorRectangle a (b ε) (W ε)))^[j] (fun p => Real.log (d.lapse p))) p| ≤
            CP * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |((partialV (exteriorRectangle a (b ε) (W ε)))^[j] d.scalar) p| ≤
            CP * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        |partialU (exteriorRectangle a (b ε) (W ε)) d.scalar p| ≤ CP * |p.1| ^ (-1 : ℝ) ∧
        (∀ i ≤ 1,
          |partialU (exteriorRectangle a (b ε) (W ε))
              ((partialV (exteriorRectangle a (b ε) (W ε)))^[i] d.scalar) p -
            partialU (exteriorRectangle a (b ε) (W ε))
              ((partialV (exteriorRectangle a (b ε) (W ε)))^[i] d.scalar) (p.1,0)| ≤
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)-1)) ∧
        (∀ i ≤ 1,
          |partialU (exteriorRectangle a (b ε) (W ε))
              ((partialV (exteriorRectangle a (b ε) (W ε)))^[i] d.radius) p -
            partialU (exteriorRectangle a (b ε) (W ε))
              ((partialV (exteriorRectangle a (b ε) (W ε)))^[i] d.radius) (p.1,0)| ≤
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1))) := by
    refine ⟨hAll.1.2.2.1,?_⟩
    intro p hp
    have hpD : p ∈ d.domain := by rw [hfull]; exact hp
    obtain ⟨hv,hr,hu,hrJ,hrI,hΩ,hω,hφ,hφu,hmφ,hmr⟩ := hAll.2.2.1 p hpD
    simp only [hfull] at hv hu hrJ hrI hω hφ hφu hmφ hmr
    refine ⟨?_,?_,hr.1,hr.2,hu.1,hu.2,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [kR,exteriorRectangle,show q+1+1=q+2 by ring] using hv.1
    · simpa only [kR,exteriorRectangle,show q+1+1=q+2 by ring] using hv.2
    · intro m hm
      exact hrJ m hm.1 hm.2
    · simpa only [kR,exteriorRectangle,show (2:ℕ)-1=1 by omega] using hrI
    · simpa only [add_sub_cancel_right] using hΩ.1
    · simpa only [add_sub_cancel_right] using hΩ.2
    · intro j hj
      exact hω j hj.1 hj.2
    · intro j hj
      exact hφ j hj.1 hj.2
    · simpa only [kR,exteriorRectangle,Real.rpow_neg_one] using hφu
    · simpa only [kR,exteriorRectangle,show (2:ℕ)-1=1 by omega] using hmφ
    · simpa only [kR,exteriorRectangle,show (2:ℕ)-1=1 by omega] using hmr
  have hS := hSize a (b ε) (W ε) (hGeom ε hε).2 d.lapse d.radius d.scalar
    hLower hTAmbient (hB ε hε d hAll.1.1 hfull)
  exact ⟨d,hAll,hΩdata,hrdata,hφdata,hpos,hTAmbient,hS⟩

end CriticalCollapse.P66ExtA
