module

public import CriticalCollapse.Proofs.P66ExtA.GeneralizedBootstrap
public import CriticalCollapse.Proofs.P66ExtA.BondiExterior

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set Geom LocRi191 C3xCont212

/-- Graph node P:exterior-region-epsilon-proposition#generalized-aux-bootstrap
(P66-BOOTSTRAP §1.3–1.4): uniform full-natural-width existence and
P1–P5 from the complete applied P52P conclusion E/A/P/BS3/N. The
predecessor includes maximality, all eight improved functionals, all
pointwise rows, the quantified BS3 statement, continuity at zero and
the top renormalized O(V) clause. No local improvement or continuity
projection is passed off as the full predecessor. Instantiating this
hypothesis still requires the actual B/L data and uniform thresholds. -/
theorem exteriorRegionEpsilonProposition_generalizedAuxBootstrap_from_p52p_contract
    {q Λ CH CP δ₁ δ₂ U a ε₀ : ℝ}
    {b W : ℝ → ℝ} {XB XL : ℝ → ℝ → ℝ × ℝ × ℝ} :
    let K := fun ε => exteriorRectangle a (b ε) (W ε)
    let Dev := fun ε => BackwardDevelopment 2 Λ (K ε) (dataR a (b ε) 0 (W ε)) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum (b ε) (XB ε) (XL ε) p).2.1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).2.2)
    ∀ (_hP52P :
    0 < U ∧ U ≤ 1 ∧
    ∀ ε ∈ Ioo 0 ε₀,
      let K := K ε
      ∃ d : Dev ε,
        IsMaximalBackwardDevelopment d ∧ d.domain = K ∧
        IsDoubleNullSolution 2 Λ K d.lapse d.radius d.scalar ∧
        (∀ p ∈ K, 0 < d.radius p) ∧
        (∀ j, ∀ p ∈ K,
          exteriorBootstrapQ K d.lapse d.radius d.scalar (q+1) δ₁ δ₂ (b ε) j p ≤ 1/2) ∧
        (∀ p ∈ K,
        (2 * CH)⁻¹ * |p.1| ^ (q+2) ≤ partialV (K) d.radius p ∧
        partialV (K) d.radius p ≤ 2 * CH * |p.1| ^ (q+2) ∧
        (2 * CH)⁻¹ * |p.1| ≤ d.radius p ∧ d.radius p ≤ 2 * CH * |p.1| ∧
        (2 * CH)⁻¹ ≤ -partialU (K) d.radius p ∧
        -partialU (K) d.radius p ≤ 2 * CH ∧
        (∀ m ∈ Icc (1 : ℕ) 3,
          |((partialV (K))^[m] d.radius) p| ≤
            CP * |p.1| ^ ((m : ℝ)*(q+1)+1)) ∧
        (∀ i ≤ 1,
          |((partialV (K))^[i] d.radius) p -
            ((partialV (K))^[i] d.radius) (p.1,0)| ≤
              CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)+1)) ∧
        (2 * CH)⁻¹ * |p.1| ^ q ≤ d.lapse p ∧ d.lapse p ≤ 2 * CH * |p.1| ^ q ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |((partialV (K))^[j] (fun p => Real.log (d.lapse p))) p| ≤
            CP * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |((partialV (K))^[j] d.scalar) p| ≤
            CP * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        |partialU (K) d.scalar p| ≤ CP * |p.1| ^ (-1 : ℝ) ∧
        (∀ i ≤ 1,
          |partialU (K)
              ((partialV (K))^[i] d.scalar) p -
            partialU (K)
              ((partialV (K))^[i] d.scalar) (p.1,0)| ≤
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)-1)) ∧
        (∀ i ≤ 1,
          |partialU (K)
              ((partialV (K))^[i] d.radius) p -
            partialU (K)
              ((partialV (K))^[i] d.radius) (p.1,0)| ≤
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)))) ∧
        (∀ G, IsCompact G → IsBPast K G → G ⊆ d.domain →
          (∀ j, ∀ p ∈ G,
            exteriorBootstrapQ d.domain d.lapse d.radius d.scalar (q+1) δ₁ δ₂ (b ε) j p ≤ 1) →
          ∀ p ∈ G,
            (2*CH)⁻¹*|b ε| ≤ d.radius p ∧
            (2*CH)⁻¹*|b ε|^(q+2) ≤ partialV d.domain d.radius p ∧ d.lapse p ≤ 2*CH) ∧
        (∀ j, ContinuousOn
          (exteriorBootstrapQ d.domain d.lapse d.radius d.scalar (q+1) δ₁ δ₂ (b ε) j) d.domain) ∧
        (∀ p ∈ d.domain, ∃ M ≥ 0, ∀ z ∈ exteriorRectangle p.1 (b ε) p.2,
          |((partialV d.domain)^[2] (exteriorRenormalized d.domain d.scalar)) z| ≤ M*z.2)),
    ∀ ε ∈ Ioo 0 ε₀,
      ∃ d : Dev ε,
        IsMaximalBackwardDevelopment d ∧ d.domain = K ε ∧
        IsDoubleNullSolution 2 Λ (K ε) d.lapse d.radius d.scalar ∧
        (∀ p ∈ K ε, 0 < d.radius p) ∧
        EqOn d.lapse
          (fun p => Real.exp (rectangleDatum (b ε) (XB ε) (XL ε) p).2.1)
          (dataR a (b ε) 0 (W ε)) ∧
        EqOn d.radius (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).1)
          (dataR a (b ε) 0 (W ε)) ∧
        EqOn d.scalar (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).2.2)
          (dataR a (b ε) 0 (W ε)) ∧
        (let K := K ε
         ∀ p ∈ K,
        (2 * CH)⁻¹ * |p.1| ^ (q+2) ≤ partialV (K) d.radius p ∧
        partialV (K) d.radius p ≤ 2 * CH * |p.1| ^ (q+2) ∧
        (2 * CH)⁻¹ * |p.1| ≤ d.radius p ∧ d.radius p ≤ 2 * CH * |p.1| ∧
        (2 * CH)⁻¹ ≤ -partialU (K) d.radius p ∧
        -partialU (K) d.radius p ≤ 2 * CH ∧
        (∀ m ∈ Icc (1 : ℕ) 3,
          |((partialV (K))^[m] d.radius) p| ≤
            CP * |p.1| ^ ((m : ℝ)*(q+1)+1)) ∧
        (∀ i ≤ 1,
          |((partialV (K))^[i] d.radius) p -
            ((partialV (K))^[i] d.radius) (p.1,0)| ≤
              CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)+1)) ∧
        (2 * CH)⁻¹ * |p.1| ^ q ≤ d.lapse p ∧ d.lapse p ≤ 2 * CH * |p.1| ^ q ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |((partialV (K))^[j] (fun p => Real.log (d.lapse p))) p| ≤
            CP * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |((partialV (K))^[j] d.scalar) p| ≤
            CP * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        |partialU (K) d.scalar p| ≤ CP * |p.1| ^ (-1 : ℝ) ∧
        (∀ i ≤ 1,
          |partialU (K)
              ((partialV (K))^[i] d.scalar) p -
            partialU (K)
              ((partialV (K))^[i] d.scalar) (p.1,0)| ≤
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)-1)) ∧
        (∀ i ≤ 1,
          |partialU (K)
              ((partialV (K))^[i] d.radius) p -
            partialU (K)
              ((partialV (K))^[i] d.radius) (p.1,0)| ≤
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)))) := by
  dsimp only
  intro hP52P ε hε
  obtain ⟨d,hmax,hEq,hsol,hpos,hA,hP,hBS,hN,hRate⟩ := hP52P.2.2 ε hε
  exact ⟨d,hmax,hEq,hsol,hpos,d.data.1,d.data.2.1,d.data.2.2,hP⟩

/-- Graph node P:exterior-region-epsilon-proposition#bondi-c3-exterior
(P66-BOOTSTRAP §1.4, §4; EXTE-CLOSE §4, TeX L.2809–2814): every Bondi
C3 row on the full natural outgoing width, uniformly in epsilon, from
the full applied P66-APP output. E/A/P/BS3/N, all TOP clauses and both
radius asymptotic rows are explicit in the predecessor. The Bondi
constant is fixed before endpoints, data and epsilon; the actual inverse
radius is used on each closed radial image. -/
theorem exteriorRegionEpsilonProposition_bondiC3Exterior_from_p66app_contract
    : ∀ {CH CP CT Λ : ℝ}, 0 < CH → 0 ≤ CP → 0 ≤ CT → Λ ≤ 0 →
    ∃ B > 0, ∀ (q CA δ₁ δ₂ U a ε₀ : ℝ)
      (b W : ℝ → ℝ) (XB XL : ℝ → ℝ → ℝ × ℝ × ℝ),
    let K := fun ε => exteriorRectangle a (b ε) (W ε)
    let Dev := fun ε => BackwardDevelopment 2 Λ (K ε) (dataR a (b ε) 0 (W ε)) ∅ (fun _ => 0)
      (fun p => Real.exp (rectangleDatum (b ε) (XB ε) (XL ε) p).2.1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).1)
      (fun p => (rectangleDatum (b ε) (XB ε) (XL ε) p).2.2)
    (∀ ε ∈ Ioo 0 ε₀, a < b ε ∧ b ε < 0 ∧ 0 < W ε) →
    ∀ (_hP66App :
    0 < U ∧ U ≤ 1 ∧
    ∀ ε ∈ Ioo 0 ε₀,
      let K := K ε
      ∃ d : Dev ε,
        IsMaximalBackwardDevelopment d ∧ d.domain = K ∧
        IsDoubleNullSolution 2 Λ K d.lapse d.radius d.scalar ∧
        (∀ p ∈ K, 0 < d.radius p) ∧
        (∀ j, ∀ p ∈ K,
          exteriorBootstrapQ K d.lapse d.radius d.scalar (q+1) δ₁ δ₂ (b ε) j p ≤ 1/2) ∧
        (∀ p ∈ K,
        (2 * CH)⁻¹ * |p.1| ^ (q+2) ≤ partialV (K) d.radius p ∧
        partialV (K) d.radius p ≤ 2 * CH * |p.1| ^ (q+2) ∧
        (2 * CH)⁻¹ * |p.1| ≤ d.radius p ∧ d.radius p ≤ 2 * CH * |p.1| ∧
        (2 * CH)⁻¹ ≤ -partialU (K) d.radius p ∧
        -partialU (K) d.radius p ≤ 2 * CH ∧
        (∀ m ∈ Icc (1 : ℕ) 3,
          |((partialV (K))^[m] d.radius) p| ≤
            CP * |p.1| ^ ((m : ℝ)*(q+1)+1)) ∧
        (∀ i ≤ 1,
          |((partialV (K))^[i] d.radius) p -
            ((partialV (K))^[i] d.radius) (p.1,0)| ≤
              CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)+1)) ∧
        (2 * CH)⁻¹ * |p.1| ^ q ≤ d.lapse p ∧ d.lapse p ≤ 2 * CH * |p.1| ^ q ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |((partialV (K))^[j] (fun p => Real.log (d.lapse p))) p| ≤
            CP * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        (∀ j ∈ Icc (1 : ℕ) 2,
          |((partialV (K))^[j] d.scalar) p| ≤
            CP * |p.1| ^ ((j : ℝ)*(q+1))) ∧
        |partialU (K) d.scalar p| ≤ CP * |p.1| ^ (-1 : ℝ) ∧
        (∀ i ≤ 1,
          |partialU (K)
              ((partialV (K))^[i] d.scalar) p -
            partialU (K)
              ((partialV (K))^[i] d.scalar) (p.1,0)| ≤
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)-1)) ∧
        (∀ i ≤ 1,
          |partialU (K)
              ((partialV (K))^[i] d.radius) p -
            partialU (K)
              ((partialV (K))^[i] d.radius) (p.1,0)| ≤
                CP * p.2 * |p.1| ^ (((i : ℝ)+1)*(q+1)))) ∧
        (∀ G, IsCompact G → IsBPast K G → G ⊆ d.domain →
          (∀ j, ∀ p ∈ G,
            exteriorBootstrapQ d.domain d.lapse d.radius d.scalar (q+1) δ₁ δ₂ (b ε) j p ≤ 1) →
          ∀ p ∈ G,
            (2*CH)⁻¹*|b ε| ≤ d.radius p ∧
            (2*CH)⁻¹*|b ε|^(q+2) ≤ partialV d.domain d.radius p ∧ d.lapse p ≤ 2*CH) ∧
        (∀ j, ContinuousOn
          (exteriorBootstrapQ d.domain d.lapse d.radius d.scalar (q+1) δ₁ δ₂ (b ε) j) d.domain) ∧
        (∀ p ∈ d.domain, ∃ M ≥ 0, ∀ z ∈ exteriorRectangle p.1 (b ε) p.2,
          |((partialV d.domain)^[2] (exteriorRenormalized d.domain d.scalar)) z| ≤ M*z.2) ∧
        (IsDoubleNullSolution 3 Λ K d.lapse d.radius d.scalar ∧
          ∀ p ∈ K,
            |((partialV K)^[3] d.scalar) p| ≤ CT*|p.1|^(3*(q+1)) ∧
            |((partialV K)^[3] (fun p => Real.log (d.lapse p))) p| ≤ CT*|p.1|^(3*(q+1)) ∧
            |((partialV K)^[4] d.radius) p| ≤ CT*|p.1|^(4*(q+1)+1) ∧
            |partialU K ((partialV K)^[2] d.scalar) p| ≤ CT*|p.1|^(2*(q+1)-1)) ∧
        (∀ p ∈ K,
          |d.radius p+p.1/2| ≤ CA*|p.1|^(q+2) ∧
          |partialU K d.radius p+1/2| ≤ CA*|p.1|^(q+1))),
    ∀ ε ∈ Ioo 0 ε₀, ∃ d : Dev ε,
      IsMaximalBackwardDevelopment d ∧ d.domain = K ε ∧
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
  intro CH CP CT Λ hCH hCP hCT hΛ
  let C := 2*CH+CP+CT+1
  have hC : 1 ≤ C := by dsimp [C]; linarith
  have hHC : 2*CH ≤ C := by dsimp [C]; linarith
  have hPC : CP ≤ C := by dsimp [C]; linarith
  have hTC : CT ≤ C := by dsimp [C]; linarith
  have hC0 : 0 < C := by linarith
  obtain ⟨B,hB,hBondi⟩ := exteriorRegionEpsilonProposition_bondiC3Exterior_of_inputs hC hΛ
  refine ⟨B,hB,?_⟩
  intro q CA δ₁ δ₂ U a ε₀ b W XB XL
  dsimp only
  intro hDomains hApp ε hε
  obtain ⟨d,hmax,hEq,hsol,hpos,hA,hPoints,hBS,hN,hRate,hTop,hAsymptotic⟩ := hApp.2.2 ε hε
  obtain ⟨hab,hb,hW⟩ := hDomains ε hε
  refine ⟨d,hmax,hEq,?_⟩
  apply hBondi a (b ε) (W ε) q hab hb hW d.lapse d.radius d.scalar
  refine ⟨hTop.1,?_⟩
  intro p hp
  obtain ⟨hvL,hvU,hrL,hrU,huL,huU,hrRows,hrDiff,hΩL,hΩU,hω,hφ,hφu,hmφ,hmr⟩ := hPoints p hp
  have hx : 0 < |p.1| := abs_pos.mpr (hp.1.2.trans_lt hb).ne
  have hr0 : 0 ≤ d.radius p := (by positivity : 0 ≤ (2*CH)⁻¹*|p.1|).trans hrL
  have hInv : C⁻¹ ≤ (2*CH)⁻¹ := (inv_le_inv₀ hC0 (by positivity)).mpr hHC
  have mono {z x : ℝ} (h : |z| ≤ CP*x) (hx : 0 ≤ x) : |z| ≤ C*x :=
    h.trans (mul_le_mul_of_nonneg_right hPC hx)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · calc
      |p.1|/C = C⁻¹*|p.1| := by ring
      _ ≤ (2*CH)⁻¹*|p.1| := mul_le_mul_of_nonneg_right hInv (abs_nonneg p.1)
      _ ≤ d.radius p := hrL
  · rw [abs_of_nonneg hr0]
    exact hrU.trans (mul_le_mul_of_nonneg_right hHC (abs_nonneg p.1))
  · calc
      |p.1|^(q+2)/C = C⁻¹*|p.1|^(q+2) := by ring
      _ ≤ (2*CH)⁻¹*|p.1|^(q+2) := mul_le_mul_of_nonneg_right hInv (by positivity)
      _ ≤ partialV (exteriorRectangle a (b ε) (W ε)) d.radius p := hvL
  · exact hvU.trans (mul_le_mul_of_nonneg_right hHC (by positivity))
  · calc
      |p.1|^q/C = C⁻¹*|p.1|^q := by ring
      _ ≤ (2*CH)⁻¹*|p.1|^q := mul_le_mul_of_nonneg_right hInv (by positivity)
      _ ≤ d.lapse p := hΩL
  · exact hΩU.trans (mul_le_mul_of_nonneg_right hHC (by positivity))
  · have hu : |partialU (exteriorRectangle a (b ε) (W ε)) d.radius p| ≤ 2*CH := by
      have hCHInv : 0 < (2*CH)⁻¹ := by positivity
      rw [abs_of_nonpos (by linarith)]
      exact huU
    exact hu.trans hHC
  · have hh := mono hφu (Real.rpow_nonneg (abs_nonneg p.1) (-1 : ℝ))
    simpa only [Real.rpow_neg_one,div_eq_mul_inv] using hh
  · intro j hj
    have hjhi := hj.2
    by_cases hj3 : j = 3
    · subst j
      exact (hTop.2 p hp).1.trans
        (mul_le_mul_of_nonneg_right hTC (by positivity))
    · exact mono (hφ j ⟨hj.1,by omega⟩) (by positivity)
  · intro j hj
    exact mono (hrRows j ⟨le_trans (by norm_num) hj.1,hj.2⟩) (by positivity)

end CriticalCollapse.P66ExtA
