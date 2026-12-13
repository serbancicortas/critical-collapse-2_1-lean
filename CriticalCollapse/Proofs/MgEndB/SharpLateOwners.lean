module

public import CriticalCollapse.Proofs.MgEndB.PsiOwner
public import CriticalCollapse.Proofs.MgEndB.LateModelBounds

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgh1290 Mgp282
open scoped NNReal

/-- mgHolder_sharp: the literal sharp Psi constant is instantiated internally. -/
theorem mgHolder_sharp {k : ℕ} {At E S : ℝ} {Λ R ρ₀ a u₀ A : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hu : u₀ ∈ Ico 0 a) (haρ : a ≤ 2 * ρ₀) (hDp : deltaP a ⊆ D)
    (hS1 : r (u₀,a) ≤ (1 - Elem.dataMass Λ R d ρ₀) ^ 3 / (2000 * (1 + |Λ|)))
    (hA : 0 < A)
    (hpt : ∀ q ∈ bondiDomain D r 0 a, |q.2*bondiX D r φ a q| ≤ A)
    (hptw : ∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
      |bondiX D r φ a q| ≤ (A+At)*q.2^(-1+(1/100:ℝ)/2))
    (hens : ∀ t ∈ Ico 0 a,
      (∫ y in (0:ℝ)..r (t,a), y*partialV (bondiImage D r a) (bondiW D r φ a) (uB D r t,y)^2) ≤ E^2 ∧
      (∫ y in (0:ℝ)..r (t,a),
        (bondiW D r φ a (uB D r t,y)-bondiGamBar D r a (uB D r t,y)*bondiX D r φ a (uB D r t,y))^2/y) ≤ E^2 ∧
      (∫ y in (0:ℝ)..r (t,a), y*partialV (bondiImage D r a) (bondiX D r φ a) (uB D r t,y)^2) ≤ S)
    (hAt : 0 ≤ At) (hE : 0 ≤ E) (hS : 0 ≤ S) :
    let σ : ℝ := 1 / 100
    let δs := 1-Elem.dataMass Λ R d ρ₀
    let c4 := |Λ| * (4*(A+At)/(δs*Real.sqrt σ))*E/2
    let CG := psiSourceConstant Λ δs σ A At E S (uB D r a) R+240*c4^2*R^5*uB D r a*E^2
    let C4 := 3*|Λ| *R/δs+25*(2*|Λ| *A^2/δs)^2*R^3+|Λ| /δs*(2/σ)^2*R+1500*c4^2*R^(5+σ)
    let I := psiSlice D r φ a σ 0 0
    let K := Real.sqrt (13 * (I + 25 * CG) * Real.exp (C4 * a))

    ∀ t ∈ Ico u₀ a, ∀ b ∈ Icc 0 (r (t,a)),
      let U := bondiImage D r a
      let s := uB D r t
      let X := bondiX D r φ a
      let w := bondiW D r φ a
      let gb := bondiGamBar D r a
      let δ := 1 - Elem.dataMass Λ R d ρ₀
      |w (s,b) - w (s,0)| ≤ (2 * K / σ) * b ^ (σ / 2) ∧
      |w (s,b) - gb (s,b) * X (s,b)| ≤ K * b ^ (σ / 2) ∧
      (0 < b → |partialV U X (s,b)| ≤
        3 * K * b ^ (-1 + σ / 2) + 2 * |Λ| * A / δ) ∧
      |X (s,b) - X (s,0)| ≤ (6 * K / σ) * b ^ (σ / 2) + (2 * |Λ| * A / δ) * b ∧
      X (s,0) = w (s,0) := by
  intro σ δs c4 CG C4 I K
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hv : ∀ p ∈ deltaP a, 0 < partialV D r p := fun p hp =>
    ((mgReg_regularRegion hΛ hd hρ hm).2.2 p (hDp hp)
      ((mem_deltaP_iff.mp hp).2.2.1.trans haρ)).1
  have hPsi := mgPsiPrime_sharp hΛ hd hf hρ hm ha hDp hv haρ hA.le hAt hE hS hpt hptw hens
  exact holder_model_slices hΛ hd hρ hm hu haρ hDp (by norm_num [σ]) (Real.sqrt_nonneg _)
    (fun q ⟨p, hp, he⟩ => hpt q ⟨p, ⟨hu.1.trans hp.1, hp.2⟩, he⟩)
    (fun q ⟨p, hp, he⟩ => hPsi.2 q ⟨p, ⟨hu.1.trans hp.1, hp.2⟩, he⟩)

/-- mgCentreValue_sharp: the literal sharp Psi constant is instantiated internally. -/
theorem mgCentreValue_sharp {k : ℕ} {At E S : ℝ} {Λ R ρ₀ a u₀ A : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hu : u₀ ∈ Ico 0 a) (haρ : a ≤ 2 * ρ₀) (hDp : deltaP a ⊆ D)
    (hS1 : r (u₀,a) ≤ (1 - Elem.dataMass Λ R d ρ₀) ^ 3 / (2000 * (1 + |Λ|)))
    (hA : 0 < A)
    (hpt : ∀ q ∈ bondiDomain D r 0 a, |q.2*bondiX D r φ a q| ≤ A)
    (hptw : ∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
      |bondiX D r φ a q| ≤ (A+At)*q.2^(-1+(1/100:ℝ)/2))
    (hens : ∀ t ∈ Ico 0 a,
      (∫ y in (0:ℝ)..r (t,a), y*partialV (bondiImage D r a) (bondiW D r φ a) (uB D r t,y)^2) ≤ E^2 ∧
      (∫ y in (0:ℝ)..r (t,a),
        (bondiW D r φ a (uB D r t,y)-bondiGamBar D r a (uB D r t,y)*bondiX D r φ a (uB D r t,y))^2/y) ≤ E^2 ∧
      (∫ y in (0:ℝ)..r (t,a), y*partialV (bondiImage D r a) (bondiX D r φ a) (uB D r t,y)^2) ≤ S)
    (hAt : 0 ≤ At) (hE : 0 ≤ E) (hS : 0 ≤ S) :
    let σ : ℝ := 1 / 100
    let δs := 1-Elem.dataMass Λ R d ρ₀
    let c4 := |Λ| * (4*(A+At)/(δs*Real.sqrt σ))*E/2
    let CG := psiSourceConstant Λ δs σ A At E S (uB D r a) R+240*c4^2*R^5*uB D r a*E^2
    let C4 := 3*|Λ| *R/δs+25*(2*|Λ| *A^2/δs)^2*R^3+|Λ| /δs*(2/σ)^2*R+1500*c4^2*R^(5+σ)
    let I := psiSlice D r φ a σ 0 0
    let Kψ := Real.sqrt (13 * (I + 25 * CG) * Real.exp (C4 * a))
    let δ := 1 - Elem.dataMass Λ R d ρ₀
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let U := bondiImage D r a
    let rs := r (u₀,a)
    let X₀ := sSup ((fun y => |X (uB D r u₀,y)|) '' Icc 0 rs)
    let H : ℝ → ℝ := fun y => (6 * Kψ / σ) * y ^ (σ / 2) + (2 * |Λ| * A / δ) * y
    let Mstar := 2 * X₀ + H rs + (1002/1000 : ℝ) *
      (24 * Kψ * rs ^ (σ / 2) / σ ^ 2 + 4 * |Λ| * A * rs / δ)
    let KX := Mstar + H rs

    ∀ u ∈ Ico u₀ a, sSup ((fun s => |X (uB D r s,0)|) '' Icc u₀ u) ≤ Mstar := by
  intro σ δs c4 CG C4 I Kψ δ X w gb U rs X₀ H Mstar KX
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hv : ∀ p ∈ deltaP a, 0 < partialV D r p := fun p hp =>
    ((mgReg_regularRegion hΛ hd hρ hm).2.2 p (hDp hp)
      ((mem_deltaP_iff.mp hp).2.2.1.trans haρ)).1
  have hPsi := mgPsiPrime_sharp hΛ hd hf hρ hm ha hDp hv haρ hA.le hAt hE hS hpt hptw hens
  exact mgCentreValue_of_holder hΛ hd hρ hm hu haρ hDp (Real.sqrt_nonneg _) hA.le
    (fun q ⟨p, hp, he⟩ => hPsi.2 q ⟨p, ⟨hu.1.trans hp.1, hp.2⟩, he⟩)
    (mgHolder_sharp hΛ hd hf hρ hm hu haρ hDp hS1 hA hpt hptw hens hAt hE hS)

/-- mgLip_sharp: the literal sharp Psi constant is instantiated internally. -/
theorem mgLip_sharp {k : ℕ} {At E S : ℝ} {Λ R ρ₀ a u₀ A : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hu : u₀ ∈ Ico 0 a) (haρ : a ≤ 2 * ρ₀) (hDp : deltaP a ⊆ D)
    (hS1 : r (u₀,a) ≤ (1 - Elem.dataMass Λ R d ρ₀) ^ 3 / (2000 * (1 + |Λ|)))
    (hA : 0 < A)
    (hpt : ∀ q ∈ bondiDomain D r 0 a, |q.2*bondiX D r φ a q| ≤ A)
    (hptw : ∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
      |bondiX D r φ a q| ≤ (A+At)*q.2^(-1+(1/100:ℝ)/2))
    (hens : ∀ t ∈ Ico 0 a,
      (∫ y in (0:ℝ)..r (t,a), y*partialV (bondiImage D r a) (bondiW D r φ a) (uB D r t,y)^2) ≤ E^2 ∧
      (∫ y in (0:ℝ)..r (t,a),
        (bondiW D r φ a (uB D r t,y)-bondiGamBar D r a (uB D r t,y)*bondiX D r φ a (uB D r t,y))^2/y) ≤ E^2 ∧
      (∫ y in (0:ℝ)..r (t,a), y*partialV (bondiImage D r a) (bondiX D r φ a) (uB D r t,y)^2) ≤ S)
    (hAt : 0 ≤ At) (hE : 0 ≤ E) (hS : 0 ≤ S) :
    let σ : ℝ := 1 / 100
    let δs := 1-Elem.dataMass Λ R d ρ₀
    let c4 := |Λ| * (4*(A+At)/(δs*Real.sqrt σ))*E/2
    let CG := psiSourceConstant Λ δs σ A At E S (uB D r a) R+240*c4^2*R^5*uB D r a*E^2
    let C4 := 3*|Λ| *R/δs+25*(2*|Λ| *A^2/δs)^2*R^3+|Λ| /δs*(2/σ)^2*R+1500*c4^2*R^(5+σ)
    let I := psiSlice D r φ a σ 0 0
    let Kψ := Real.sqrt (13 * (I + 25 * CG) * Real.exp (C4 * a))
    let δ := 1 - Elem.dataMass Λ R d ρ₀
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let U := bondiImage D r a
    let rs := r (u₀,a)
    let X₀ := sSup ((fun y => |X (uB D r u₀,y)|) '' Icc 0 rs)
    let H : ℝ → ℝ := fun y => (6 * Kψ / σ) * y ^ (σ / 2) + (2 * |Λ| * A / δ) * y
    let Mstar := 2 * X₀ + H rs + (1002/1000 : ℝ) *
      (24 * Kψ * rs ^ (σ / 2) / σ ^ 2 + 4 * |Λ| * A * rs / δ)
    let KX := Mstar + H rs

    (∀ p ∈ deltaP a, u₀ ≤ p.1 →
      let q := chartMap (uB D r) r p
      let gam := bondiGam D Ω r a
      |X q| ≤ KX ∧
      |w q| ≤ Mstar + (2 * Kψ / σ) * rs ^ (σ / 2) ∧
      |bondiY D r φ a q| ≤ (501 / 1000 : ℝ) * KX ∧
      (0 < q.2 → |partialV U w q| ≤ Kψ * q.2 ^ (-1 + σ / 2) ∧
        |partialV U X q| ≤ 3 * Kψ * q.2 ^ (-1 + σ / 2) + 2 * |Λ| * A / δ) ∧
      (0 ≤ hawkingMass Λ D Ω r p ∧ hawkingMass Λ D Ω r p ≤ 1 - δ) ∧
      gam q / (2 * gb q) ≤ (δ + |Λ| * q.2 ^ 2)⁻¹ ∧
      (1 ≤ gb q ∧ gb q ≤ 1 + |Λ| * q.2 ^ 2 / δ) ∧
      (2 ≤ gam q ∧ gam q ≤ 2 / δ) ∧
      (0 ≤ partialV U gb q ∧ partialV U gb q = |Λ| * q.2 * gam q ∧
        |Λ| * q.2 * gam q ≤ 2 * |Λ| * q.2 / δ) ∧
      (0 ≤ partialV U (partialV U gb) q ∧
        partialV U (partialV U gb) q = |Λ| * gam q * (1 + q.2 ^ 2 * X q ^ 2))) ∧
    BddAbove ((remainderIntegrand D Ω r φ) '' remainderRegion u₀ a) := by
  intro σ δs c4 CG C4 I Kψ δ X w gb U rs X₀ H Mstar KX
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hv : ∀ p ∈ deltaP a, 0 < partialV D r p := fun p hp =>
    ((mgReg_regularRegion hΛ hd hρ hm).2.2 p (hDp hp)
      ((mem_deltaP_iff.mp hp).2.2.1.trans haρ)).1
  have hPsi := mgPsiPrime_sharp hΛ hd hf hρ hm ha hDp hv haρ hA.le hAt hE hS hpt hptw hens
  exact mgLip_of_holder_centre hΛ hd hρ hm hu haρ hDp (Real.sqrt_nonneg _) hA.le hS1
    (fun q ⟨p, hp, he⟩ => hPsi.2 q ⟨p, ⟨hu.1.trans hp.1, hp.2⟩, he⟩)
    (mgHolder_sharp hΛ hd hf hρ hm hu haρ hDp hS1 hA hpt hptw hens hAt hE hS)
    (mgCentreValue_sharp hΛ hd hf hρ hm hu haρ hDp hS1 hA hpt hptw hens hAt hE hS)

/-- mgModelBounds_sharp: the literal sharp Psi constant is instantiated internally. -/
theorem mgModelBounds_sharp {k : ℕ} {At E S : ℝ} {Λ R ρ₀ a u₀ A : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hu : u₀ ∈ Ico 0 a) (haρ : a ≤ 2 * ρ₀) (hDp : deltaP a ⊆ D)
    (hS1 : r (u₀,a) ≤ (1 - Elem.dataMass Λ R d ρ₀) ^ 3 / (2000 * (1 + |Λ|)))
    (hA : 0 < A)
    (hpt : ∀ q ∈ bondiDomain D r 0 a, |q.2*bondiX D r φ a q| ≤ A)
    (hptw : ∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
      |bondiX D r φ a q| ≤ (A+At)*q.2^(-1+(1/100:ℝ)/2))
    (hens : ∀ t ∈ Ico 0 a,
      (∫ y in (0:ℝ)..r (t,a), y*partialV (bondiImage D r a) (bondiW D r φ a) (uB D r t,y)^2) ≤ E^2 ∧
      (∫ y in (0:ℝ)..r (t,a),
        (bondiW D r φ a (uB D r t,y)-bondiGamBar D r a (uB D r t,y)*bondiX D r φ a (uB D r t,y))^2/y) ≤ E^2 ∧
      (∫ y in (0:ℝ)..r (t,a), y*partialV (bondiImage D r a) (bondiX D r φ a) (uB D r t,y)^2) ≤ S)
    (hAt : 0 ≤ At) (hE : 0 ≤ E) (hS : 0 ≤ S) :
    let σ : ℝ := 1 / 100
    let δs := 1-Elem.dataMass Λ R d ρ₀
    let c4 := |Λ| * (4*(A+At)/(δs*Real.sqrt σ))*E/2
    let CG := psiSourceConstant Λ δs σ A At E S (uB D r a) R+240*c4^2*R^5*uB D r a*E^2
    let C4 := 3*|Λ| *R/δs+25*(2*|Λ| *A^2/δs)^2*R^3+|Λ| /δs*(2/σ)^2*R+1500*c4^2*R^(5+σ)
    let I := psiSlice D r φ a σ 0 0
    let Kψ := Real.sqrt (13 * (I + 25 * CG) * Real.exp (C4 * a))
    let δ := 1 - Elem.dataMass Λ R d ρ₀
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let U := bondiImage D r a
    let rs := r (u₀,a)
    let X₀ := sSup ((fun y => |X (uB D r u₀,y)|) '' Icc 0 rs)
    let H : ℝ → ℝ := fun y => (6 * Kψ / σ) * y ^ (σ / 2) + (2 * |Λ| * A / δ) * y
    let Mstar := 2 * X₀ + H rs + (1002/1000 : ℝ) *
      (24 * Kψ * rs ^ (σ / 2) / σ ^ 2 + 4 * |Λ| * A * rs / δ)
    let KX := Mstar + H rs

    let cv := (1/2 : ℝ) * Real.exp (-2 * |Λ| * R ^ 2 / δ)
    (∀ p ∈ D, p.2 ≤ 2 * ρ₀ →
      cv ≤ partialV D r p ∧ partialV D r p ≤ 1/2 ∧
      2 * cv ≤ derivWithin (uB D r) (Icc 0 (2*R)) p.1 ∧
      derivWithin (uB D r) (Icc 0 (2*R)) p.1 ≤ 1 ∧
      4 * cv ^ 2 ≤ Ω p ∧ Ω p ≤ 1/δ ∧
      cv ≤ -partialU D r p ∧ -partialU D r p ≤ (1 + |Λ| * R ^ 2 / δ) / 2) ∧
    (∀ p ∈ deltaP a, u₀ ≤ p.1 →
      let q := chartMap (uB D r) r p
      |partialV D φ p| = partialV D r p * |bondiX D r φ a q| ∧
      |partialV D φ p| ≤ KX / 2 ∧
      |partialU D φ p| = derivWithin (uB D r) (Icc 0 (2*R)) p.1 * |bondiY D r φ a q| ∧
      |partialU D φ p| ≤ (501/1000 : ℝ) * KX) := by
  intro σ δs c4 CG C4 I Kψ δ X w gb U rs X₀ H Mstar KX
  exact mgModelBounds_of_lip hΛ hd hρ hm hu haρ
    (fun p hp => ⟨hDp hp, (mem_deltaP_iff.mp hp).2.2.1.trans haρ⟩)
    (mgLip_sharp hΛ hd hf hρ hm hu haρ hDp hS1 hA hpt hptw hens hAt hE hS)

/-- mgThm_K_bounds_sharp: the literal sharp Psi constant is instantiated internally. -/
theorem mgThm_K_bounds_sharp {k : ℕ} {At E S : ℝ} {Λ R ρ₀ a u₀ A : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hu : u₀ ∈ Ico 0 a) (haρ : a ≤ 2 * ρ₀) (hDp : deltaP a ⊆ D)
    (hS1 : r (u₀,a) ≤ (1 - Elem.dataMass Λ R d ρ₀) ^ 3 / (2000 * (1 + |Λ|)))
    (hA : 0 < A)
    (hpt : ∀ q ∈ bondiDomain D r 0 a, |q.2*bondiX D r φ a q| ≤ A)
    (hptw : ∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
      |bondiX D r φ a q| ≤ (A+At)*q.2^(-1+(1/100:ℝ)/2))
    (hens : ∀ t ∈ Ico 0 a,
      (∫ y in (0:ℝ)..r (t,a), y*partialV (bondiImage D r a) (bondiW D r φ a) (uB D r t,y)^2) ≤ E^2 ∧
      (∫ y in (0:ℝ)..r (t,a),
        (bondiW D r φ a (uB D r t,y)-bondiGamBar D r a (uB D r t,y)*bondiX D r φ a (uB D r t,y))^2/y) ≤ E^2 ∧
      (∫ y in (0:ℝ)..r (t,a), y*partialV (bondiImage D r a) (bondiX D r φ a) (uB D r t,y)^2) ≤ S)
    (hAt : 0 ≤ At) (hE : 0 ≤ E) (hS : 0 ≤ S) :
    let σ : ℝ := 1 / 100
    let δs := 1-Elem.dataMass Λ R d ρ₀
    let c4 := |Λ| * (4*(A+At)/(δs*Real.sqrt σ))*E/2
    let CG := psiSourceConstant Λ δs σ A At E S (uB D r a) R+240*c4^2*R^5*uB D r a*E^2
    let C4 := 3*|Λ| *R/δs+25*(2*|Λ| *A^2/δs)^2*R^3+|Λ| /δs*(2/σ)^2*R+1500*c4^2*R^(5+σ)
    let I := psiSlice D r φ a σ 0 0
    let Kψ := Real.sqrt (13 * (I + 25 * CG) * Real.exp (C4 * a))
    let δ := 1 - Elem.dataMass Λ R d ρ₀
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let U := bondiImage D r a
    let rs := r (u₀,a)
    let X₀ := sSup ((fun y => |X (uB D r u₀,y)|) '' Icc 0 rs)
    let H : ℝ → ℝ := fun y => (6 * Kψ / σ) * y ^ (σ / 2) + (2 * |Λ| * A / δ) * y
    let Mstar := 2 * X₀ + H rs + (1002/1000 : ℝ) *
      (24 * Kψ * rs ^ (σ / 2) / σ ^ 2 + 4 * |Λ| * A * rs / δ)
    let KX := Mstar + H rs

    ∃ Krem : ℝ,
      Krem = sSup ((remainderIntegrand D Ω r φ) '' remainderRegion u₀ a) ∧
      let cv := (1/2 : ℝ) * Real.exp (-2 * |Λ| * R^2 / δ)
      let K := max (2*KX) (max Krem (max ((4*cv^2)⁻¹)
        (max (1/δ) (max ((1 + |Λ| * R^2/δ)/2+1) cv⁻¹))))
      1 ≤ K ∧ ∀ p ∈ deltaP a,
        |partialU D φ p| + |partialV D φ p| ≤ K ∧
        K⁻¹ ≤ Ω p ∧ Ω p ≤ K ∧
        K⁻¹ ≤ partialV D r p ∧ partialV D r p ≤ K ∧
        K⁻¹ ≤ -partialU D r p ∧ -partialU D r p ≤ K := by
  intro σ δs c4 CG C4 I Kψ δ X w gb U rs X₀ H Mstar KX
  exact mgThm_K_bounds_of_lip hΛ hd hρ hm hu haρ
    (fun p hp => ⟨hDp hp, (mem_deltaP_iff.mp hp).2.2.1.trans haρ⟩)
    (mgLip_sharp hΛ hd hf hρ hm hu haρ hDp hS1 hA hpt hptw hens hAt hE hS)

end CriticalCollapse.MgEndB
