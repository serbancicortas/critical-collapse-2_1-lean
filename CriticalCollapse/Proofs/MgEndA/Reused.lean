module

public import CriticalCollapse.Proofs.Mgi284.H2CoeffOwner
public import CriticalCollapse.Proofs.Mgapp295.H2BC
public import CriticalCollapse.Proofs.Mgi284.H2Owner
public import CriticalCollapse.Proofs.Mgi284.SharpOwner4

@[expose] public section
namespace CriticalCollapse.MgEndA
open Set Filter Topology MeasureTheory Mgd230 Mg155 Cont180 Mgv242 Mgp282 Mgh1290 Mgi284

/-- Graph node MG-H2#coeff-kappa: reuse the complete
original-cone export, with all three coefficients, all BB bounds, and both
inequalities of the error sum. Its source type is preserved exactly. -/
theorem mgH2_coeffKappa {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2 * ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀,a) ≤ δ ^ 3 / (2000 * (1 + |Λ|)))
    {A At : ℝ} (hA : 0 < A) (hAt : 0 < At)
    (hinit : sSup ((fun y => bondiX D r φ a (uB D r u₀,y) ^ 2) '' Icc 0 (r (u₀,a))) +
      (∫ y in (0 : ℝ)..r (u₀,a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀,y) ^ 2) ≤ A ^ 2 / 1000)
    (hinitw : (∫ y in (0 : ℝ)..r (u₀,a), y ^ (-(1 / 100 : ℝ)) *
      partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀,y) ^ 2) ≤ At ^ 2 / 1000)
    {u₂ : ℝ} (hu₂ : u₂ ∈ Ico u₀ a)
    (hS2 : r (u₂,a) ≤ δ ^ 2 * (1 / 100 : ℝ) /
      (2000 * (1 + |Λ|) * (A + At + 1) ^ 2))
    {r₁ : ℝ} (hr₁ : r₁ ∈ Ioc 0 (r (u₂,a)))
    {u₁ : ℝ} (h21 : u₂ ≤ u₁) (h1a : u₁ < a)
    (h1v : u₁ ≤ generatorV hd hDp hv ⟨hu.1.trans hu₂.1,hu₂.2⟩ r₁ ⟨hr₁.1.le,hr₁.2⟩) :
    let hu₂0 : u₂ ∈ Ico 0 a := ⟨hu.1.trans hu₂.1,hu₂.2⟩
    let ρ : ℝ := 1 / 100
    let δ := 1 - Elem.dataMass Λ R φd ρ₀
    let U := bondiImage D r a
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let s0 := uB D r u₂
    let s1 := uB D r u₁
    let rad := fun s label => generatorRadius hd hDp hv hu₂0 s label
    let E := Real.sqrt (mgH2SupEnergySq U w gb s0 rad
      (mgH2TruncationFamily s0 s1 r₁ (generatorEndTime D r u₂ a)))
    let W := |Λ| / δ * (A + At + 1) ^ 2 / Real.sqrt ρ
    let c1 := 4 * (A + At) / (δ * Real.sqrt ρ)
    let gam := bondiGam D Ω r a
    let nw := nullDerivative U gb w
    let e1 := fun q : ℝ × ℝ => q.2 * partialU U gb q * partialV U X q * (2 * nw q + partialV U w q)
    let e2 := fun q : ℝ × ℝ => (1 / 2 : ℝ) * q.2 * partialV U gb q * partialV U w q ^ 2
    let e3 := fun q : ℝ × ℝ => (gb q - 1) * nw q * partialV U w q
    let e4 := fun q : ℝ × ℝ => X q * (partialU U gb q + q.2 * partialU U (partialV U gb) q) * (2 * nw q + partialV U w q)
    let I := fun f : ℝ × ℝ → ℝ => ∫ s in s0..s1, ∫ y in (0 : ℝ)..rad s r₁, f (s,y)
    (∀ t ∈ Icc u₂ u₁, ∀ b ∈ Ioc 0 (rad (uB D r t) r₁),
      |partialU U gam (uB D r t,b)| ≤ c1 * b ^ (ρ / 2) * E ∧
      |partialU U (partialV U gb) (uB D r t,b)| ≤ |Λ| * c1 * b ^ (1 + ρ / 2) * E ∧
      |partialU U gb (uB D r t,b)| ≤ |Λ| * c1 / 2 * b ^ (2 + ρ / 2) * E) ∧
    (I (fun q => q.2 * partialV U w q ^ 2) ≤ 2 * r (u₂,a) * E ^ 2) ∧
    (I (fun q => q.2 * nw q ^ 2) ≤ r (u₂,a) * E ^ 2) ∧
    (I (fun q => q.2 ^ (1 + 2 * ρ)) ≤ r (u₂,a) ^ (3 + 2 * ρ)) ∧
    |I e1| + |I e2| + |I e3| + |I e4| ≤ 42 * W * r (u₂,a) ^ 2 * E ^ 2 ∧
      42 * W * r (u₂,a) ^ 2 * E ^ 2 ≤ (21 / 1000000 : ℝ) * E ^ 2 := by
  apply Mgi284.mgH2CoeffKappa <;> assumption

/-- Graph node MG-H2#h2bc: reuse the
complete actual-family Hardy and second-derivative export, including the
sharp constant and the eta bound with inherited S1. -/
theorem mgH2_h2bc {k : ℕ} {Λ R δ : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ} {a ρ₀ : ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R φd D Ω r φ)
    (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q) (ha2 : a ≤ 2*ρ₀)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a) (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀,a) ≤ δ^3 / (2000*(1+|Λ|)))
    (H2a :
      let U := bondiImage D r a
      let w := bondiW D r φ a
      let gb := bondiGamBar D r a
      let s0 := uB D r u₀
      let rad := fun s label => generatorRadius hd hDp hv hu s label
      let K := ⋃ t ∈ Ico u₀ a, mgH2TruncationFamily s0 (uB D r t)
        (r (u₀,a)) (generatorEndTime D r u₀ a)
      let E2 := mgH2SupEnergySq U w gb s0 rad K
      let I0 := ∫ y in (0 : ℝ)..r (u₀,a), y * partialV U w (s0,y)^2
      BddAbove ((fun p : ℝ × ℝ => mgH2TruncationEnergy U w gb s0 rad p.1 p.2) '' K) ∧
      E2 ≤ (10001/10000 : ℝ)*I0) :
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let X := bondiX D r φ a
    let gb := bondiGamBar D r a
    let s0 := uB D r u₀
    let rad := fun s label => generatorRadius hd hDp hv hu s label
    let K := ⋃ t ∈ Ico u₀ a, mgH2TruncationFamily s0 (uB D r t)
      (r (u₀,a)) (generatorEndTime D r u₀ a)
    let E2 := mgH2SupEnergySq U w gb s0 rad K
    let I0 := ∫ y in (0 : ℝ)..r (u₀,a), y * partialV U w (s0,y)^2
    let H := fun t => ∫ y in (0 : ℝ)..r (t,a),
      (w (uB D r t,y) - gb (uB D r t,y)*X (uB D r t,y))^2/y
    let S2 := fun t => ∫ y in (0 : ℝ)..r (t,a), y * partialV U X (uB D r t,y)^2
    let eta := 2*|Λ| * r (u₀,a)/δ^(3/2 : ℝ)
    sSup (H '' Ico u₀ a) ≤ E2 ∧
      sSup (S2 '' Ico u₀ a) ≤ (3*Real.sqrt E2+eta)^2 ∧
      (3*Real.sqrt E2+eta)^2 ≤ 10*I0+1 ∧ eta ≤ 1/1000 := by
  apply Mgapp295.mgH2_h2bc <;> assumption

/-- Graph node MG-H2: reuse the complete owner
with A and Atilde fixed before the S2 slice and its initial energy I0. -/
theorem mgH2 {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    {a vp : ℝ}
    (haFirst : IsLeast {u | ∃ v, (u, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} a)
    (hvFirst : IsLeast {v | (a, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} vp)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀, a) ≤ δ ^ 3 / (2000 * (1 + |Λ|)))
    {A At : ℝ} (hA : 0 < A) (hAt : 0 < At)
    (hinit : sSup ((fun y => bondiX D r φ a (uB D r u₀, y) ^ 2) '' Icc 0 (r (u₀, a))) +
        ∫ y in (0 : ℝ)..r (u₀, a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀, y) ^ 2 ≤
      A ^ 2 / 1000)
    (hinitw : (∫ y in (0 : ℝ)..r (u₀,a), y ^ (-(1 / 100 : ℝ)) *
      partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀,y) ^ 2) ≤ At ^ 2 / 1000) :
    let hd := hmax.1
    let hc := Fs224.mgCentreReduction hmax hΛ hρ₀ hm haFirst hvFirst
    let hDp : deltaP a ⊆ D := fun _ hq => (hc.2.2.2.1 hq).1
    let hv : ∀ q ∈ deltaP a, 0 < partialV D r q := fun q hq =>
      ((mgReg_regularRegion hΛ hd hρ₀ hm).2.2 q (hc.2.2.2.1 hq).1 (hc.2.2.2.1 hq).2).1
    ∃ (u₂ : ℝ) (hu₂ : u₂ ∈ Ico u₀ a),
      r (u₂,a) ≤ δ ^ 2 * (1 / 100 : ℝ) / (2000 * (1 + |Λ|) * (A + At + 1) ^ 2) ∧
      let hu₂0 : u₂ ∈ Ico 0 a := ⟨hu.1.trans hu₂.1,hu₂.2⟩
      let U := bondiImage D r a
      let w := bondiW D r φ a
      let X := bondiX D r φ a
      let gb := bondiGamBar D r a
      let s0 := uB D r u₂
      let rad := fun s label => generatorRadius hd hDp hv hu₂0 s label
      let K := ⋃ t ∈ Ico u₂ a, mgH2TruncationFamily s0 (uB D r t)
        (r (u₂,a)) (generatorEndTime D r u₂ a)
      let E2 := mgH2SupEnergySq U w gb s0 rad K
      let I0 := ∫ y in (0 : ℝ)..r (u₂,a), y * partialV U w (s0,y) ^ 2
      let H := fun t => ∫ y in (0 : ℝ)..r (t,a), (w (uB D r t,y) - gb (uB D r t,y) * X (uB D r t,y)) ^ 2 / y
      let S2 := fun t => ∫ y in (0 : ℝ)..r (t,a), y * partialV U X (uB D r t,y) ^ 2
      E2 ≤ (10001 / 10000 : ℝ) * I0 ∧
        sSup (H '' Ico u₂ a) ≤ E2 ∧ sSup (S2 '' Ico u₂ a) ≤ 10 * I0 + 1 := by
  apply Mgi284.mgH2 <;> assumption

/-- Graph node MG-PSIp#sharp-constants: reuse the
complete common-constant enlargement on the original cone, including all
H1/weighted energy bounds and the actual combined H2 energy. -/
theorem mgPsiPrime_sharpConstants {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ}
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hmax : IsMaximalDevelopment k Λ R φd D Ω r φ) (hΛ : Λ < 0)
    (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
    {ρ₀ : ℝ} (hρ₀ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R φd ρ₀ < 1)
    {a vp : ℝ}
    (haFirst : IsLeast {u | ∃ v, (u, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} a)
    (hvFirst : IsLeast {v | (a, v) ∈ (domainOfDependence R \ D) ∩
      {q : ℝ × ℝ | q.2 ≤ 2 * ρ₀}} vp)
    {u₀ : ℝ} (hu : u₀ ∈ Ico 0 a)
    {δ : ℝ} (hδ : δ = 1 - Elem.dataMass Λ R φd ρ₀)
    (hS1 : r (u₀, a) ≤ δ ^ 3 / (2000 * (1 + |Λ|)))
    {A At : ℝ} (hA : 0 < A) (hAt : 0 < At)
    (hinit : sSup ((fun y => bondiX D r φ a (uB D r u₀, y) ^ 2) '' Icc 0 (r (u₀, a))) +
        ∫ y in (0 : ℝ)..r (u₀, a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀, y) ^ 2 ≤
      A ^ 2 / 1000)
    (hinitw : (∫ y in (0 : ℝ)..r (u₀,a), y ^ (-(1 / 100 : ℝ)) *
      partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u₀,y) ^ 2) ≤ At ^ 2 / 1000) :
    let hd := hmax.1
    let hc := Fs224.mgCentreReduction hmax hΛ hρ₀ hm haFirst hvFirst
    let hDp : deltaP a ⊆ D := fun _ hq => (hc.2.2.2.1 hq).1
    let hv : ∀ q ∈ deltaP a, 0 < partialV D r q := fun q hq =>
      ((mgReg_regularRegion hΛ hd hρ₀ hm).2.2 q (hc.2.2.2.1 hq).1 (hc.2.2.2.1 hq).2).1
    let hzero : (0 : ℝ) ∈ Ico 0 a := ⟨le_rfl,hu.1.trans_lt hu.2⟩
    let U := bondiImage D r a
    let ps := bondiPsi D r φ a
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let S := fun t => ∫ y in (0 : ℝ)..r (t,a), partialV U ps (uB D r t,y) ^ 2
    let Sw := fun t => ∫ y in (0 : ℝ)..r (t,a), y ^ (-(1 / 100 : ℝ)) * partialV U ps (uB D r t,y) ^ 2
    let F := fun q : ℝ × ℝ => partialV U ps q ^ 2 / q.2 + ps q ^ 2 / q.2 ^ 3
    let Fw := fun q => q.2 ^ (-(1 / 100 : ℝ)) * F q
    let H := fun t => ∫ y in (0 : ℝ)..r (t,a), (w (uB D r t,y) - gb (uB D r t,y) * X (uB D r t,y)) ^ 2 / y
    let S2 := fun t => ∫ y in (0 : ℝ)..r (t,a), y * partialV U X (uB D r t,y) ^ 2
    let rad := fun s label => generatorRadius hd hDp hv hzero s label
    let K := ⋃ t ∈ Ico 0 a, mgH2TruncationFamily (uB D r 0) (uB D r t) (r (0,a)) (generatorEndTime D r 0 a)
    let Eglobal := mgH2SupEnergySq U w gb (uB D r 0) rad K
    ∃ Asharp ≥ A, ∃ Atsharp ≥ At, ∃ Esharp > 0, ∃ Ssharp > 0,
      0 < Asharp ∧ 0 < Atsharp ∧
      (∀ q ∈ bondiDomain D r 0 a,
        |q.2 * X q| ≤ (34 / 1000 : ℝ) * Asharp ∧ (34 / 1000 : ℝ) * Asharp ≤ Asharp / 2 ∧
          |q.2 * X q| ≤ Asharp / 2) ∧
      IntegrableOn F (bondiDomain D r 0 a) volume ∧
      sSup (S '' Ico 0 a) + (∫ q in bondiDomain D r 0 a, F q) ≤ Asharp ^ 2 / 5 ∧
      (∀ q ∈ bondiDomain D r 0 a,
        |q.2 ^ (1 - (1 / 100 : ℝ) / 2) * X q| ≤ (Asharp + Atsharp) / 30 ∧
          (Asharp + Atsharp) / 30 ≤ Asharp + Atsharp) ∧
      IntegrableOn Fw (bondiDomain D r 0 a) volume ∧
      sSup (Sw '' Ico 0 a) + (∫ q in bondiDomain D r 0 a, Fw q) ≤ (Asharp ^ 2 + Atsharp ^ 2) / 50 ∧
      (Asharp ^ 2 + Atsharp ^ 2) / 50 ≤ Asharp ^ 2 + Atsharp ^ 2 ∧
      (∀ t ∈ Ico 0 a,
        (∫ y in (0 : ℝ)..r (t,a), y * partialV U w (uB D r t,y) ^ 2) ≤ Esharp ^ 2 ∧
        (∫ y in (0 : ℝ)..r (t,a), (w (uB D r t,y) - gb (uB D r t,y) * X (uB D r t,y)) ^ 2 / y) ≤ Esharp ^ 2 ∧
        (∫ y in (0 : ℝ)..r (t,a), y * partialV U X (uB D r t,y) ^ 2) ≤ Ssharp) ∧
      BddAbove ((fun p : ℝ × ℝ => mgH2TruncationEnergy U w gb (uB D r 0) rad p.1 p.2) '' K) ∧
      Eglobal ≤ Esharp ^ 2 ∧ sSup (H '' Ico 0 a) ≤ Esharp ^ 2 ∧ sSup (S2 '' Ico 0 a) ≤ Ssharp ∧
      (∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
        |X q| ≤ (Asharp + Atsharp) * q.2 ^ (-1 + (1 / 100 : ℝ) / 2)) := by
  apply Mgi284.mgPsiPrimeSharpConstants_complete <;> assumption

end CriticalCollapse.MgEndA
