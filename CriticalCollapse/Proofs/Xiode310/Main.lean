module

public import CriticalCollapse.Proofs.Rii283.XiExports
public import CriticalCollapse.Proofs.Rii283.XiData
public import CriticalCollapse.Proofs.Rii283.UniformCurveData
public import CriticalCollapse.Proofs.R1fu287.Main

@[expose] public section

namespace CriticalCollapse.Xiode310

open Set MeasureTheory DoubleNull Riixi300

/-- Graph node P:main-proposition-region-ii#xi-ode-and-I-bound
(main-2026-12-04.tex L.1559–1581): parameterized by the curve-data constant `A > 0`
before `U` and `CI`, for arbitrary source fields on `D = regionI ∪ E`. -/
theorem xiOdeAndIBound_of_curveData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ CI > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := regionI c Λ uIn ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let α := alphaC c
      let γ := Model2.renormLapse D Ω2 r; let θ := Model2.renormDvPhi D r φ
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u); let rC : ℝ → ℝ := fun u => r (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
      let I : ℝ × ℝ → ℝ := fun q =>
        (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU D (fun p => Real.log (ξ p)) q
      (∀ p ∈ E,
        partialV D (fun q => Real.log (ξ q)) p = θ p ^ 2 * partialV D r p ∧
        partialU D (fun q => θ q ^ 2 * partialV D r q) p =
          -(Λ / 2) * r p * γC p.1 * ξ p * (θ p ^ 2 * partialV D r p) - partialU D φ p * partialV D φ p ∧
        partialU D (fun q => Real.log (ξ q)) p =
          -(Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)) *
              (θ (p.1, vCurve c Λ p.1) ^ 2 * partialV D r (p.1, vCurve c Λ p.1)) +
            (|Λ| / 2) * γC p.1 * (r p * ξ p - rC p.1) +
            ∫ v' in vCurve c Λ p.1..p.2,
              ((Λ / 2) * γ (p.1, v') * partialV D r (p.1, v') - partialU D φ (p.1, v') * partialV D φ (p.1, v')) ∧
        partialU D ξ p = |p.1|⁻¹ * ξ p * ((ξ p - 1) * |p.1| ^ (2 - α) - c ^ 2 - α - |p.1| * I p) ∧
        |I p| ≤ CI * (
          |Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)| * |p.1| ^ (2 - α) * |vCurve c Λ p.1|⁻¹ +
            (ξ p + 1) * (|γC p.1| * |p.1| ^ (c ^ 2 + 2) + |p.1| ^ (3 - 2 * α)) +
            ∫ v' in vCurve c Λ p.1..p.2, (γ (p.1, v') * partialV D r (p.1, v') +
              |partialU D φ (p.1, v') * partialV D φ (p.1, v')|)) ∧
        |I p| ≤ CI * (|p.1| ^ (1 - α) + ∫ v' in vCurve c Λ p.1..p.2,
          (γ (p.1, v') * partialV D r (p.1, v') + |partialU D φ (p.1, v') * partialV D φ (p.1, v')|))) ∧
      (∀ p ∈ E, HasDerivWithinAt (fun t => ξ (t, p.2)) (partialU D ξ p) (Icc uTilde (uCurve c Λ p.2)) p.1) ∧
      ContDiffOn ℝ 1 ξ E ∧ ContinuousOn I E := by
  exact Rii283.Xi.xiOdeAndIBound n hn Λ hΛ A hA

/-- Graph node P:main-proposition-region-ii#xi-ode-and-I-bound
(main-2026-12-04.tex L.1559–1581): root export matching `CONSTANT_SCOPE: C(n,|Lambda|)`.
Chooses the curve-data constant `A` from `n` and `|Λ|` via `Rii283.uniformCurveCData`
(Proposition 3.1) before `U` and `CI`, then universally quantifies `c`, `uIn`, the
fields, and the bootstrap corner. -/
theorem xiOdeAndIBound (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ A > 0, ∃ U > 0, ∃ CI > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := regionI c Λ uIn ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ → HasCurveCData c Λ uIn D A Ω2 r φ →
      (∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let α := alphaC c
      let γ := Model2.renormLapse D Ω2 r; let θ := Model2.renormDvPhi D r φ
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u); let rC : ℝ → ℝ := fun u => r (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
      let I : ℝ × ℝ → ℝ := fun q =>
        (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU D (fun p => Real.log (ξ p)) q
      (∀ p ∈ E,
        partialV D (fun q => Real.log (ξ q)) p = θ p ^ 2 * partialV D r p ∧
        partialU D (fun q => θ q ^ 2 * partialV D r q) p =
          -(Λ / 2) * r p * γC p.1 * ξ p * (θ p ^ 2 * partialV D r p) - partialU D φ p * partialV D φ p ∧
        partialU D (fun q => Real.log (ξ q)) p =
          -(Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)) *
              (θ (p.1, vCurve c Λ p.1) ^ 2 * partialV D r (p.1, vCurve c Λ p.1)) +
            (|Λ| / 2) * γC p.1 * (r p * ξ p - rC p.1) +
            ∫ v' in vCurve c Λ p.1..p.2,
              ((Λ / 2) * γ (p.1, v') * partialV D r (p.1, v') - partialU D φ (p.1, v') * partialV D φ (p.1, v')) ∧
        partialU D ξ p = |p.1|⁻¹ * ξ p * ((ξ p - 1) * |p.1| ^ (2 - α) - c ^ 2 - α - |p.1| * I p) ∧
        |I p| ≤ CI * (
          |Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)| * |p.1| ^ (2 - α) * |vCurve c Λ p.1|⁻¹ +
            (ξ p + 1) * (|γC p.1| * |p.1| ^ (c ^ 2 + 2) + |p.1| ^ (3 - 2 * α)) +
            ∫ v' in vCurve c Λ p.1..p.2, (γ (p.1, v') * partialV D r (p.1, v') +
              |partialU D φ (p.1, v') * partialV D φ (p.1, v')|)) ∧
        |I p| ≤ CI * (|p.1| ^ (1 - α) + ∫ v' in vCurve c Λ p.1..p.2,
          (γ (p.1, v') * partialV D r (p.1, v') + |partialU D φ (p.1, v') * partialV D φ (p.1, v')|))) ∧
      (∀ p ∈ E, HasDerivWithinAt (fun t => ξ (t, p.2)) (partialU D ξ p) (Icc uTilde (uCurve c Λ p.2)) p.1) ∧
      ContDiffOn ℝ 1 ξ E ∧ ContinuousOn I E := by
  exact Rii283.Xi.xiOdeAndIBound_fixedCurveData n hn Λ hΛ

/-- Graph node P:main-proposition-region-ii#xi-ode-and-I-bound
(main-2026-12-04.tex L.1305–1311, L.1533–1581): parameterized Region I curve-data
variant with the redundant `IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω2 r φ`
antecedent removed (`UniqueDiffOn ℝ (regionI c Λ uIn)` is discharged directly from
the threshold via `R1fu287.regionI_uniqueDiffOn`). -/
theorem xiOdeAndIBound_sourceCurveData_of_curveData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0)
    (A : ℝ) (hA : 0 < A) :
    ∃ U > 0, ∃ CI > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := regionI c Λ uIn ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      (∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let α := alphaC c
      let γ := Model2.renormLapse D Ω2 r; let θ := Model2.renormDvPhi D r φ
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u); let rC : ℝ → ℝ := fun u => r (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
      let I : ℝ × ℝ → ℝ := fun q =>
        (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU D (fun p => Real.log (ξ p)) q
      (∀ p ∈ E,
        partialV D (fun q => Real.log (ξ q)) p = θ p ^ 2 * partialV D r p ∧
        partialU D (fun q => θ q ^ 2 * partialV D r q) p =
          -(Λ / 2) * r p * γC p.1 * ξ p * (θ p ^ 2 * partialV D r p) - partialU D φ p * partialV D φ p ∧
        partialU D (fun q => Real.log (ξ q)) p =
          -(Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)) *
              (θ (p.1, vCurve c Λ p.1) ^ 2 * partialV D r (p.1, vCurve c Λ p.1)) +
            (|Λ| / 2) * γC p.1 * (r p * ξ p - rC p.1) +
            ∫ v' in vCurve c Λ p.1..p.2,
              ((Λ / 2) * γ (p.1, v') * partialV D r (p.1, v') - partialU D φ (p.1, v') * partialV D φ (p.1, v')) ∧
        partialU D ξ p = |p.1|⁻¹ * ξ p * ((ξ p - 1) * |p.1| ^ (2 - α) - c ^ 2 - α - |p.1| * I p) ∧
        |I p| ≤ CI * (
          |Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)| * |p.1| ^ (2 - α) * |vCurve c Λ p.1|⁻¹ +
            (ξ p + 1) * (|γC p.1| * |p.1| ^ (c ^ 2 + 2) + |p.1| ^ (3 - 2 * α)) +
            ∫ v' in vCurve c Λ p.1..p.2, (γ (p.1, v') * partialV D r (p.1, v') +
              |partialU D φ (p.1, v') * partialV D φ (p.1, v')|)) ∧
        |I p| ≤ CI * (|p.1| ^ (1 - α) + ∫ v' in vCurve c Λ p.1..p.2,
          (γ (p.1, v') * partialV D r (p.1, v') + |partialU D φ (p.1, v') * partialV D φ (p.1, v')|))) ∧
      (∀ p ∈ E, HasDerivWithinAt (fun t => ξ (t, p.2)) (partialU D ξ p) (Icc uTilde (uCurve c Λ p.2)) p.1) ∧
      ContDiffOn ℝ 1 ξ E ∧ ContinuousOn I E := by
  let q : ℝ := (2 * (n : ℝ) - 1) / (2 * n)
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hqlo : 3 / 4 ≤ q := by dsimp [q]; rw [le_div_iff₀ (by positivity)]; linarith
  have hqhi : q < 1 := by dsimp [q]; exact (div_lt_one (by positivity)).2 (by linarith)
  let K : ℝ := (4 : ℝ) ^ (-2 - 1 / (2 * q)) * |Λ| ^ (1 / q)
  have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
  have hK : 0 < K := by dsimp [K]; positivity
  let UB : ℝ := Riabc272.bootstrapThreshold Λ q K
  have hUB : 0 < UB := Riabc272.riaBc_threshold_positive hΛ hqlo hqhi hK
  obtain ⟨UX, hUX, CI, hCI, HX⟩ := Rii283.Xi.riiXi n hn Λ hΛ A hA
  obtain ⟨UC, hUC, HC⟩ := Rii283.scalarApproxOnCurveC_curve_inputs n hn Λ hΛ A hA
  refine ⟨min UX (min UC UB), lt_min hUX (lt_min hUC hUB), CI, hCI, ?_⟩
  intro c hc uIn huIn Ω2 r φ uTilde vTilde hTilde E D hSol hdata hBoot
  have huX : uIn ∈ Ico (-UX) 0 := ⟨by linarith [huIn.1, min_le_left UX (min UC UB)], huIn.2⟩
  have huC : uIn ∈ Ico (-UC) 0 :=
    ⟨by linarith [huIn.1, min_le_right UX (min UC UB), min_le_left UC UB], huIn.2⟩
  have huB : |uIn| ≤ Riabc272.bootstrapThreshold Λ (c ^ 2) (R1fu287.r1fK c |Λ|) := by
    have hKeq : R1fu287.r1fK c |Λ| = K := by
      unfold R1fu287.r1fK zC
      rw [hc]
    rw [hc, hKeq, abs_of_neg huIn.2]
    linarith [huIn.1, min_le_right UX (min UC UB), min_le_right UC UB]
  have hRI : UniqueDiffOn ℝ (regionI c Λ uIn) :=
    R1fu287.regionI_uniqueDiffOn hΛ (by rw [hc]; exact hqlo) (by rw [hc]; exact hqhi) huIn.2 huB
  have hcurve := HC c hc uIn huC Ω2 r φ hdata
  have hdataD : HasCurveCData c Λ uIn D A Ω2 r φ :=
    Rii283.Xi.hasCurveCData_extension hSol hRI subset_union_left (fun p hp => (hcurve p hp).1) hdata
  exact HX c hc uIn huX Ω2 r φ uTilde vTilde hTilde hSol hdataD hBoot

/-- Graph node P:main-proposition-region-ii#xi-ode-and-I-bound
(main-2026-12-04.tex L.1305–1311, L.1533–1581; `CONSTANT_SCOPE: C(n,|Lambda|)`):
Region I curve-data root export with `A` chosen from `n` and `|Λ|` via
`Rii283.uniformCurveCData` before `U` and `CI`, and with the redundant
`IsDoubleNullSolution 2 Λ (regionI c Λ uIn) Ω2 r φ` antecedent removed. -/
theorem xiOdeAndIBound_sourceCurveData (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ A > 0, ∃ U > 0, ∃ CI > 0,
      ∀ c : ℝ, c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) → ∀ uIn ∈ Ico (-U) 0,
      ∀ Ω2 r φ : ℝ × ℝ → ℝ, ∀ uTilde vTilde : ℝ,
      (uTilde, vTilde) ∈ regionII c Λ uIn →
      let E := regionIIBootXi c Λ uIn uTilde vTilde
      let D := regionI c Λ uIn ∪ E
      IsDoubleNullSolution 2 Λ D Ω2 r φ →
      HasCurveCData c Λ uIn (regionI c Λ uIn) A Ω2 r φ →
      (∀ p ∈ regionIIBootXi c Λ uIn uTilde vTilde,
        |Ω2 p / partialV D r p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - alphaC c) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) →
      let α := alphaC c
      let γ := Model2.renormLapse D Ω2 r; let θ := Model2.renormDvPhi D r φ
      let γC : ℝ → ℝ := fun u => γ (u, vCurve c Λ u); let rC : ℝ → ℝ := fun u => r (u, vCurve c Λ u)
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γC q.1
      let I : ℝ × ℝ → ℝ := fun q =>
        (ξ q - 1) * |q.1| ^ (1 - α) - (c ^ 2 + α) / |q.1| - partialU D (fun p => Real.log (ξ p)) q
      (∀ p ∈ E,
        partialV D (fun q => Real.log (ξ q)) p = θ p ^ 2 * partialV D r p ∧
        partialU D (fun q => θ q ^ 2 * partialV D r q) p =
          -(Λ / 2) * r p * γC p.1 * ξ p * (θ p ^ 2 * partialV D r p) - partialU D φ p * partialV D φ p ∧
        partialU D (fun q => Real.log (ξ q)) p =
          -(Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)) *
              (θ (p.1, vCurve c Λ p.1) ^ 2 * partialV D r (p.1, vCurve c Λ p.1)) +
            (|Λ| / 2) * γC p.1 * (r p * ξ p - rC p.1) +
            ∫ v' in vCurve c Λ p.1..p.2,
              ((Λ / 2) * γ (p.1, v') * partialV D r (p.1, v') - partialU D φ (p.1, v') * partialV D φ (p.1, v')) ∧
        partialU D ξ p = |p.1|⁻¹ * ξ p * ((ξ p - 1) * |p.1| ^ (2 - α) - c ^ 2 - α - |p.1| * I p) ∧
        |I p| ≤ CI * (
          |Riid288.curveK c Λ * (c ^ 2 + 2) * |p.1| ^ (c ^ 2 + 1)| * |p.1| ^ (2 - α) * |vCurve c Λ p.1|⁻¹ +
            (ξ p + 1) * (|γC p.1| * |p.1| ^ (c ^ 2 + 2) + |p.1| ^ (3 - 2 * α)) +
            ∫ v' in vCurve c Λ p.1..p.2, (γ (p.1, v') * partialV D r (p.1, v') +
              |partialU D φ (p.1, v') * partialV D φ (p.1, v')|)) ∧
        |I p| ≤ CI * (|p.1| ^ (1 - α) + ∫ v' in vCurve c Λ p.1..p.2,
          (γ (p.1, v') * partialV D r (p.1, v') + |partialU D φ (p.1, v') * partialV D φ (p.1, v')|))) ∧
      (∀ p ∈ E, HasDerivWithinAt (fun t => ξ (t, p.2)) (partialU D ξ p) (Icc uTilde (uCurve c Λ p.2)) p.1) ∧
      ContDiffOn ℝ 1 ξ E ∧ ContinuousOn I E := by
  obtain ⟨_, _, A, hA, _⟩ := Rii283.uniformCurveCData n hn Λ hΛ
  obtain ⟨U, hU, CI, hCI, H⟩ := xiOdeAndIBound_sourceCurveData_of_curveData n hn Λ hΛ A hA
  exact ⟨A, hA, U, hU, CI, hCI, H⟩

end CriticalCollapse.Xiode310
