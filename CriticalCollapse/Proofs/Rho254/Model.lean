module

public import CriticalCollapse.Proofs.Core239.GaugeDevelopment
public import CriticalCollapse.Proofs.Core239.GaugeModel
public import CriticalCollapse.Proofs.Rho254.Main
public import CriticalCollapse.Proofs.Rho254.Restrict

/-!
# GT-CT-MAIN#rho-extension, clause (c): model gauge and restriction to `Δ(0, v_*)`

Source: §1.2(c) (L.76-L.88), proof §2.3 steps 4-5
(L.218-L.241).  The core-run solution (`Main.lean`) is carried to the model gauge by the landed
transport `Core239.ctxVc_modelDevelopment` (`h := 2ϱ_{F*}`, GT-CT-G "Conversely"), which gives a
frozen `IsDevelopment` of the extended datum `ψ = E₂φ_d` on `Δ(0, v^E)`, `v^E = 2ϱ(δ) ≥ v⁰`;
`Restrict.lean` restricts it to `Δ(0, v_*)`, `v_* = min(v⁰, 2ρ_*)`, where the cone datum is
`φ_d(v/2)` because `v/2 ≤ ρ_*`.
-/

@[expose] public section
namespace CriticalCollapse.Rho254
open Set YClass GAb1 GtCt14 Loc4 Abel GtCore148 ReadyD179 Ctr220 Core239
open CentreExt SmallSet2.Unique DoubleNull

/-- Graph node GT-CT-MAIN#rho-extension (c) (proof L.218-L.241):
with `v⁰ := (15/16)δ_*⁰((5/2)M)` and `v_* := min(v⁰, 2ρ_*)`, for every `0 < ρ_* ≤ 1` and
`φ_d ∈ 𝒴_α([0,ρ_*])` with `‖φ_d‖_𝒴 ≤ M`, there are a centre trace `F` in the CORE ball of radius
`K = C_A2 (45/2) M + 1` on `[0, δ_*⁰((5/2)M)]` and a centre-normalised solution `X ∈ UJ(F)` such
that the model-gauge image of `X` under `h := 2 r(0,·)` has reach `h(δ) ≥ v⁰`, and its
restriction to the closed triangle `Δ(0,v_*)` is a `C²` development (frozen carrier
`IsDevelopment 2`: the equations, RC with `r = 0` exactly on `Γ` and `m = 0` on `Γ`, model gauge
`r(0,v) = v/2`, cone data `φ(0,v) = φ_d(v/2)`) of `φ_d` with outer radius `v_*/2`.
The centre trace of the restriction is the restriction of `F`. -/
theorem gtCtMainRhoExtension_modelDevelopment (Λ α : ℝ) (hΛ : Λ < 0)
    (hα : 1 / 2 < α ∧ α < 1) (M : ℝ) (hM : 0 < M) :
    0 < v0 Λ α M ∧
    ∀ (ρ : ℝ) (φd : ℝ → ℝ), 0 < ρ → ρ ≤ 1 → MemY α ρ φd → yNorm α ρ φd ≤ M →
      let δ := deltaStar Λ α (5 / 2 * M)
      let β := α - 1 / 2
      let K := Inv216.ballRadius α (5 / 2 * M)
      0 < vStar Λ α M ρ ∧ vStar Λ α M ρ ≤ 2 * ρ ∧ vStar Λ α M ρ ≤ v0 Λ α M ∧
      K = Inv216.cA2 α * (45 / 2) * M + 1 ∧
      ∃ (F : ℝ → ℝ) (X : Triple), F ∈ traceBall β δ K (φd 0) ∧ X ∈ classUJ Λ F 0 δ ∧
        let r := toNullField X.1
        let h := fun s => 2 * r (0, s)
        let hi := Function.invFunOn h (Icc 0 δ)
        let rm := fun p : ℝ × ℝ => r (hi p.1, hi p.2)
        let φm := fun p : ℝ × ℝ => toNullField X.2.2 (hi p.1, hi p.2)
        let Ωm := fun p : ℝ × ℝ => Real.exp (toNullField X.2.1 (hi p.1, hi p.2)) /
          (derivWithin h (Icc 0 δ) (hi p.1) * derivWithin h (Icc 0 δ) (hi p.2))
        v0 Λ α M ≤ h δ ∧
        IsDevelopment 2 Λ (h δ / 2) (ext2 ρ φd) (centreTriangle 0 (h δ)) Ωm rm φm ∧
        IsDevelopment 2 Λ (vStar Λ α M ρ / 2) φd (centreTriangle 0 (vStar Λ α M ρ)) Ωm rm φm := by
  obtain ⟨hv0, -, hcore⟩ := gtCtMainRhoExtension_coreRun Λ α hΛ hα M hM
  refine ⟨hv0, ?_⟩
  intro ρ φd hρ hρ1 hφ hφM
  dsimp only
  have h := hcore ρ φd hρ hρ1 hφ hφM
  dsimp only at h
  obtain ⟨-, -, -, hδ, -, hK, hvs, hvs2ρ, hvsv0, F, X, hF, hX, -, -, -, -, -, hreach, hcone,
    -, hsol, -, -, -⟩ := h
  refine ⟨hvs, hvs2ρ, hvsv0, hK, F, X, hF, hX, ?_⟩
  set δ := deltaStar Λ α (5 / 2 * M) with hδdef
  have hc : HasRegularCentreOn Λ (centreTriangle 0 δ) centerLine
      (fun q => Real.exp (toNullField X.2.1 q)) (toNullField X.1) := by
    simpa only [zero_add] using classUJ_regularCentre hΛ hδ hX
  have hcone' : ∀ v ∈ Icc 0 δ, toNullField X.2.2 (0, v) = ext2 ρ φd (toNullField X.1 (0, v)) := by
    intro v hv
    have := hcone v hv
    simp only [toNullField, Function.comp, rhoTMap, sub_zero, add_zero]
    exact this
  have hdev := ctxVc_modelDevelopment hΛ hδ hsol hc hcone'
  have hgm := ctxVc_modelGauge hΛ hδ hsol hc
  dsimp only at hdev hgm
  obtain ⟨-, -, -, -, hDm, -, -, -⟩ := hgm
  rw [hDm] at hdev
  have hhδ : 2 * toNullField X.1 (0, δ) = 2 * centreConeRadius X δ := by
    simp only [toNullField, Function.comp, rhoTMap, sub_zero, add_zero, centreConeRadius]
  have hreach' : v0 Λ α M ≤ 2 * toNullField X.1 (0, δ) := by rw [hhδ]; exact hreach
  refine ⟨hreach', hdev, ?_⟩
  have hvs' : vStar Λ α M ρ ≤ 2 * toNullField X.1 (0, δ) := hvsv0.trans hreach'
  refine isDevelopment_restrict_triangle hdev hvs (by linarith) ?_ ?_
  · intro p hp
    exact ⟨hp.1, hp.2.1, hp.2.2.trans hvs'⟩
  · intro x hx
    exact ext2_eqOn hρ hφ.1 ⟨hx.1, by linarith [hx.2]⟩

end CriticalCollapse.Rho254
