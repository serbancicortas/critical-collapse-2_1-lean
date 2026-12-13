module

public import CriticalCollapse.Proofs.P66ExtA.ConeBondiApplication
public import CriticalCollapse.Proofs.P66ExtA.StripDevelopmentData
public import CriticalCollapse.Proofs.P66ExtA.ExteriorData

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set Geom LocRi191 C3xCont212
set_option autoImplicit false

/-- Graph nodes P:exterior-region-epsilon-proposition#generalized-aux-bootstrap,
#extra-commutation-c3 and #bondi-c3-exterior
(P66-BOOTSTRAP §§1.2–1.3,2.12; P66-CLOSE §§4–6; TeX L2795–2814):
construct one full-width development from a fixed closed strip and a
common outgoing datum smooth across zero. All incoming and outgoing
bootstrap conditions, qualitative constrained rectangle data and the
radius comparability implication are derived internally. The conclusion
retains E/A/P/BS3/N, TOP, all attained data, double-null C3 size rows and
all Bondi C3 rows for that same development. Constants precede the strip,
cone and epsilon family. The explicit fixed-strip analytic rows must
still be supplied by the complete actual source exports; they are not
renamed STRIP2-G or P66-B predecessor contracts. -/
theorem exteriorRegionEpsilonProposition_fullBondiApplication_from_closedStrip
    {q Λ CH CB CL κ K CE δ₁ δ₂ : ℝ}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hCH : 1 ≤ CH) (hCB : 0 ≤ CB) (hCL : 1 ≤ CL)
    (hκ : 0 < κ) (hK : 0 < K)
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < q+1) :
    ∃ CP CT U C B : ℝ, 0 < CP ∧ 0 < CT ∧ 0 < U ∧ U ≤ 1 ∧ 0 < C ∧ 0 < B ∧
    ∀ (a ε₀ : ℝ) (b W lo : ℝ → ℝ)
      (Ωs rs φs : ℝ → ℝ × ℝ → ℝ) (X : ℝ → ℝ → ℝ × ℝ × ℝ),
    let XB := fun ε u => (rs ε (u,0),Real.log (Ωs ε (u,0)),φs ε (u,0))
    let XL := X
    let Rect := fun ε => exteriorRectangle a (b ε) (W ε)
    let Dev := fun ε => BackwardDevelopment 2 Λ (Rect ε) (dataR a (b ε) 0 (W ε)) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum (b ε) (XB ε) (XL ε) p).2.1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).2.2)
    |a| ≤ U → 0 < ε₀ →
    (∀ ε ∈ Ioo 0 ε₀, b ε < 0 ∧ W ε ≤ 1) →
    (∀ ε ∈ Ioo 0 ε₀, a < b ε ∧ 0 < W ε ∧ lo ε < 0) →
    (∀ ε ∈ Ioo 0 ε₀,
      IsDoubleNullSolution 3 Λ (Icc a (b ε) ×ˢ Icc (lo ε) 0) (Ωs ε) (rs ε) (φs ε)) →
    (∀ ε ∈ Ioo 0 ε₀, ∀ p ∈ Icc a (b ε) ×ˢ Icc (lo ε) 0, 0 < rs ε p) →
    (∀ ε ∈ Ioo 0 ε₀,
      ContDiffOn ℝ 3 (fun w => (X ε w).2.2) (Icc (lo ε) (W ε)) ∧
      ContDiffOn ℝ 3 (fun w => (X ε w).2.1) (Icc (lo ε) (W ε)) ∧
      ContDiffOn ℝ 4 (fun w => (X ε w).1) (Icc (lo ε) (W ε))) →
    (∀ ε ∈ Ioo 0 ε₀, ∀ w ∈ Icc (lo ε) 0,
      (rs ε (b ε,w),Real.log (Ωs ε (b ε,w)),φs ε (b ε,w)) = X ε w) →
    ∀ (_hFixedStripRows : ∀ ε ∈ Ioo 0 ε₀,
      let D := Icc a (b ε) ×ˢ Icc (lo ε) 0
      let Ω := Ωs ε
      let r := rs ε
      let φ := φs ε
    (∀ u ∈ Icc a (b ε),
      |partialU D φ (u,0)| ≤ CH*|u|⁻¹ ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] φ) (u,0)| ≤ CH*|u|^((j:ℝ)*(q+1))) ∧
      (CH⁻¹*|u| ≤ r (u,0) ∧ r (u,0) ≤ CH*|u|) ∧
      (CH⁻¹ ≤ -partialU D r (u,0) ∧ -partialU D r (u,0) ≤ CH) ∧
      (CH⁻¹*|u|^((q+1)+1) ≤ partialV D r (u,0) ∧ partialV D r (u,0) ≤ CH*|u|^((q+1)+1)) ∧
      (∀ i : ℕ, 2 ≤ i → i ≤ 2+1 → |((partialV D)^[i] r) (u,0)| ≤ CH*|u|^((i:ℝ)*(q+1)+1)) ∧
      (CH⁻¹*|u|^((q+1)-1) ≤ Ω (u,0) ∧ Ω (u,0) ≤ CH*|u|^((q+1)-1)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ 2 → |((partialV D)^[j] (fun p => Real.log (Ω p))) (u,0)| ≤ CH*|u|^((j:ℝ)*(q+1)))))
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
    (_hFixedStripAsymptotic : ∀ ε ∈ Ioo 0 ε₀,
      let S := Icc a (b ε) ×ˢ Icc (lo ε) 0
      ∀ u ∈ Icc a (b ε),
      |partialU S (φs ε) (u,0)| ≤ CB*|u|^(-1:ℝ) ∧
      |partialU S (rs ε) (u,0)+1/2| ≤ CB*|u|^(q+1) ∧
      |rs ε (u,0)+u/2| ≤ CB*|u|^(q+2)),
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
      (∀ p ∈ K,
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
        |partialU K d.scalar p| ≤ C * |p.1| ^ (-1 : ℝ)) ∧
    let Q := exteriorRectangle a (b ε) (W ε)
    let I := Icc (0 : ℝ) (W ε)
    ∀ u ∈ Icc a (b ε),
      let R := fun v => d.radius (u,v)
      let J := Icc (R 0) (R (W ε))
      let V := Function.invFunOn R I
      let γ := fun ρ => Gt36.bondiGamma Q d.lapse d.radius (u,V ρ)
      let g := fun ρ => Gt36.bondiGammabar Q d.radius (u,V ρ)
      let Φ := fun ρ => d.scalar (u,V ρ)
      let N := fun ρ => partialU Q d.scalar (u,V ρ)
      ContDiffOn ℝ 3 γ J ∧ ContDiffOn ℝ 3 g J ∧
      ContDiffOn ℝ 3 Φ J ∧ ContDiffOn ℝ 3 N J ∧
      ∀ v ∈ I,
        B⁻¹/|u|^2 ≤ γ (R v) ∧ γ (R v) ≤ B/|u|^2 ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j γ J (R v)| ≤ B/|u|^(j+2)) ∧
        |g (R v)| ≤ B ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j g J (R v)| ≤ B/|u|^j) ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j Φ J (R v)| ≤ B/|u|^j) ∧
        |N (R v)| ≤ B/|u| ∧
        (∀ j ∈ Icc (1 : ℕ) 3,
          |iteratedDerivWithin j N J (R v)| ≤ B/|u|^(j+1)) := by
  obtain ⟨CP,CT,U,C,B,hCP,hCT,hU,hU1,hC,hB,hApp⟩ :=
    exteriorRegionEpsilonProposition_fullBondiApplication_from_ingoing_and_cone
      (κ := κ) (K := K) (CE := CE) hq hΛ hCH hCB hCL hδ₁ hδ₁₂ hδ₂
  refine ⟨CP,CT,U,C,B,hCP,hCT,hU,hU1,hC,hB,?_⟩
  intro a ε₀ b W lo Ωs rs φs X
  dsimp only
  intro haU hε₀ hGeom hShape hStrip hRadius hSmooth hStripData _hFixedStripRows hCone _hFixedStripAsymptotic
  let XB := fun ε u => (rs ε (u,0),Real.log (Ωs ε (u,0)),φs ε (u,0))
  have hData : ∀ ε ∈ Ioo 0 ε₀, RectangleData 3 a (b ε) 0 (W ε) (XB ε) (X ε) := by
    intro ε hε
    obtain ⟨hab,hW,hlo⟩ := hShape ε hε
    obtain ⟨hφ,hω,hr,hCrows⟩ := hCone ε hε
    have hb := (hGeom ε hε).1
    have hbp : 0 < |b ε| := abs_pos.mpr hb.ne
    apply exteriorRectangle_data hab hlo hW (by omega : 2 ≤ 3) (by omega : 3 ≤ 3)
      (hStrip ε hε) (fun u hu => hRadius ε hε (u,0) ⟨hu,hlo.le,le_rfl⟩)
    · refine ⟨hφ,hω,hr,?_⟩
      intro w hw
      have hh := hCrows w hw
      refine ⟨lt_of_lt_of_le ?_ hh.2.2.2.1,hh.2.2.2.2.2.1⟩
      positivity
    · have hh := hStripData ε hε 0 ⟨hlo.le,le_rfl⟩
      exact ⟨congrArg Prod.fst hh,congrArg (fun z => z.2.1) hh,congrArg (fun z => z.2.2) hh⟩
  have hTransfer (ε : ℝ) (hε : ε ∈ Ioo 0 ε₀)
      (d : BackwardDevelopment 2 Λ (kR a (b ε) 0 (W ε)) (dataR a (b ε) 0 (W ε)) ∅ (fun _ => 0)
        (fun p => Real.exp (rectangleDatum (b ε) (XB ε) (X ε) p).2.1)
        (fun p => (rectangleDatum (b ε) (XB ε) (X ε) p).1)
        (fun p => (rectangleDatum (b ε) (XB ε) (X ε) p).2.2)) := by
    have hd := hData ε hε
    have hd2 : RectangleData 2 a (b ε) 0 (W ε) (XB ε) (X ε) :=
      { hd with
        order := by omega
        bottom := hd.bottom.of_le (by norm_num)
        left := hd.left.of_le (by norm_num)
        radius_bottom := hd.radius_bottom.of_le (by norm_num)
        radius_left := hd.radius_left.of_le (by norm_num) }
    exact incomingDevelopment_rows_of_strip hd2 (hShape ε hε).2.2 (hGeom ε hε).1 hq hCB
      (hStrip ε hε) (hRadius ε hε) (fun _ _ => rfl)
      (hSmooth ε hε).1 (hSmooth ε hε).2.1 (hSmooth ε hε).2.2
      (hStripData ε hε) (fun _ _ => rfl) (_hFixedStripRows ε hε) (_hFixedStripAsymptotic ε hε) d
  exact hApp a ε₀ b W XB X haU hε₀ hGeom hData
    (fun ε hε d _hmax => (hTransfer ε hε d).1) hCone
    (fun ε hε d _hmax hFull => by
      simpa only [hFull] using (hTransfer ε hε d).2)

end CriticalCollapse.P66ExtA
