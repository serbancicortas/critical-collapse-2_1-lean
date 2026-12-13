module

public import CriticalCollapse.Proofs.P66ExtA.ConeApplication
public import CriticalCollapse.Proofs.P66ExtA.BondiExterior
public import CriticalCollapse.Proofs.P66ExtA.UniformSmallness

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set Geom LocRi191 C3xCont212
set_option autoImplicit false

/-- Graph nodes P:exterior-region-epsilon-proposition#generalized-aux-bootstrap,
#extra-commutation-c3 and #bondi-c3-exterior (TeX L2795–2814): a single
constructed full-width development has the complete E/A/P/BS3/N and TOP
outputs, the prescribed edge data, all printed double-null C3 rows and
all Bondi C3 rows on every closed radial image. The outgoing hypotheses
are derived from the complete cone-data conclusion, and the third
radial derivative of n-phi is derived by the frozen transport identity.
The finite minimum threshold and every constant precede the cone, data,
width and epsilon. Actual ingoing strip/corner and P66-B registration
remain explicit source-instance obligations. -/
theorem exteriorRegionEpsilonProposition_fullBondiApplication_from_ingoing_and_cone
    {q Λ CH CB CL κ K CE δ₁ δ₂ : ℝ}
    (hq : 0 ≤ q) (hΛ : Λ < 0) (hCH : 1 ≤ CH) (hCB : 0 ≤ CB) (hCL : 1 ≤ CL)
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < q+1) :
    ∃ CP CT U C B : ℝ, 0 < CP ∧ 0 < CT ∧ 0 < U ∧ U ≤ 1 ∧ 0 < C ∧ 0 < B ∧
    ∀ (a ε₀ : ℝ) (b W : ℝ → ℝ) (XB XL : ℝ → ℝ → ℝ × ℝ × ℝ),
    let Rect := fun ε => exteriorRectangle a (b ε) (W ε)
    let Dev := fun ε => BackwardDevelopment 2 Λ (Rect ε) (dataR a (b ε) 0 (W ε)) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum (b ε) (XB ε) (XL ε) p).2.1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).2.2)
    |a| ≤ U → 0 < ε₀ →
    (∀ ε ∈ Ioo 0 ε₀, b ε < 0 ∧ W ε ≤ 1) →
    (∀ ε ∈ Ioo 0 ε₀, RectangleData 3 a (b ε) 0 (W ε) (XB ε) (XL ε)) →
    ∀ (_hIngoingData : ∀ ε ∈ Ioo 0 ε₀, ∀ m : Dev ε, IsMaximalBackwardDevelopment m →
      let D := m.domain
      let Ω := m.lapse
      let r := m.radius
      let φ := m.scalar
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
  obtain ⟨CP,CT,Up,C,hCP,hCT,hUp,hUp1,hC,hSize⟩ :=
    exteriorRegionEpsilonProposition_fullApplication_from_ingoing_and_cone
      (κ := κ) (K := K) (CE := CE) hq hΛ hCH hCB hCL hδ₁ hδ₁₂ hδ₂
  obtain ⟨Us,hUs,hSmall⟩ := finite_power_threshold (fun _ : Unit => C)
    (fun _ => q+1) (fun _ => (1:ℝ)/4) (fun _ => by linarith) (fun _ => by norm_num)
  let D := C+5
  have hD : 1 ≤ D := by dsimp [D]; linarith
  have hCD : C ≤ D := by dsimp [D]; linarith
  have hD0 : 0 < D := by linarith
  have hD4 : 4 ≤ D := by dsimp [D]; linarith
  have hDI : D⁻¹ ≤ C⁻¹ := (inv_le_inv₀ hD0 hC).mpr hCD
  obtain ⟨B,hB,hBondi⟩ := exteriorRegionEpsilonProposition_bondiC3Exterior_of_inputs hD hΛ.le
  refine ⟨CP,CT,min Up Us,C,B,hCP,hCT,lt_min hUp hUs.1,(min_le_left _ _).trans hUp1,hC,hB,?_⟩
  intro a ε₀ b W XB XL
  dsimp only
  intro haU hε₀ hGeom hData hInputs hCone hBdata ε hε
  obtain ⟨d,hAll,hΩdata,hrdata,hφdata,hpos,hTop,hs,hRows⟩ :=
    hSize a ε₀ b W XB XL (haU.trans (min_le_left _ _)) hε₀ hGeom hData hInputs hCone hBdata ε hε
  have hd := hData ε hε
  have hb := (hGeom ε hε).1
  refine ⟨d,hAll,hΩdata,hrdata,hφdata,hpos,hTop,hs,hRows,?_⟩
  apply hBondi a (b ε) (W ε) q hd.u_lt hb hd.xi_lt d.lapse d.radius d.scalar
  refine ⟨hs,?_⟩
  intro p hp
  obtain ⟨hrA,huA,hvL,hvU,hrJ,hΩL,hΩU,hω,hφ,hφu⟩ := hRows p hp
  have hu : p.1 < 0 := hp.1.2.trans_lt hb
  have hx : 0 < |p.1| := abs_pos.mpr hu.ne
  have hxa : |p.1| ≤ |a| := by rw [abs_of_neg hu,abs_of_neg (hp.1.1.trans_lt hu)]; linarith [hp.1.1]
  have hsmall : C*|p.1|^(q+1) ≤ (1:ℝ)/4 :=
    hSmall |p.1| ⟨abs_nonneg _,hxa.trans (haU.trans (min_le_right _ _))⟩ ()
  have hrad : C*|p.1|^(q+2) ≤ |p.1|/4 := by
    have he : q+2 = (q+1)+1 := by ring
    rw [he,Real.rpow_add hx,Real.rpow_one]
    nlinarith [mul_le_mul_of_nonneg_right hsmall hx.le]
  have hrLow : |p.1|/4 ≤ d.radius p := by
    have hh := (abs_le.mp hrA).1
    rw [abs_of_neg hu] at hrad hh ⊢
    nlinarith
  have hrHigh : d.radius p ≤ 3*|p.1|/4 := by
    have hh := (abs_le.mp hrA).2
    rw [abs_of_neg hu] at hrad hh ⊢
    nlinarith
  have hru : |partialU (exteriorRectangle a (b ε) (W ε)) d.radius p| ≤ (3:ℝ)/4 := by
    have hh := abs_le.mp huA
    apply abs_le.mpr
    constructor <;> linarith
  have hInv4 : 1/D ≤ (1:ℝ)/4 := (one_div_le_one_div_of_le (by norm_num) hD4)
  have mono {z x : ℝ} (hh : |z| ≤ C*x) (hx' : 0 ≤ x) : |z| ≤ D*x :=
    hh.trans (mul_le_mul_of_nonneg_right hCD hx')
  refine ⟨?_,?_,?_,hvU.trans (mul_le_mul_of_nonneg_right hCD (by positivity)),?_,
    hΩU.trans (mul_le_mul_of_nonneg_right hCD (by positivity)),hru.trans (by linarith),?_,?_,?_⟩
  · calc
      |p.1|/D = (1/D)*|p.1| := by ring
      _ ≤ ((1:ℝ)/4)*|p.1| := mul_le_mul_of_nonneg_right hInv4 hx.le
      _ = |p.1|/4 := by ring
      _ ≤ d.radius p := hrLow
  · rw [abs_of_pos (hpos p hp)]
    exact hrHigh.trans (by nlinarith [mul_le_mul_of_nonneg_right hD4 hx.le])
  · simpa only [div_eq_mul_inv,mul_comm] using
      (mul_le_mul_of_nonneg_right hDI (by positivity)).trans hvL
  · simpa only [div_eq_mul_inv,mul_comm] using
      (mul_le_mul_of_nonneg_right hDI (by positivity)).trans hΩL
  · simpa only [Real.rpow_neg_one,div_eq_mul_inv] using mono hφu (by positivity)
  · intro j hj
    exact mono (hφ j hj) (by positivity)
  · intro j hj
    exact mono (hrJ j (hj.2.trans (by omega))) (by positivity)

end CriticalCollapse.P66ExtA
