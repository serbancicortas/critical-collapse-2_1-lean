module

public import CriticalCollapse.Proofs.B0ChainA.Ninth.ConvergenceSource
public import CriticalCollapse.Proofs.B0ChainA.Recovery.B0ChainA.Hyp51Source
public import CriticalCollapse.Proofs.ExtOwnerD.ClosedChain
public import CriticalCollapse.Proofs.Prio5.PhysicalBackground

@[expose] public section
namespace CriticalCollapse.Prio5
open Set B0 B0x287 Elem P51x289

/-- Graph node P51E3-lambda0 (P51-E3-ROWS L77–81, L255–268).
Construct the actual source background and auxiliary limit with the prescribed
kappa. The same parameter-only constant controls H1–H13 on the exterior,
each exterior restriction, and every admissible exponential epsilon cone.
Restriction evaluates the original within-domain derivatives pointwise. -/
theorem p51e3Lambda0_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    let κ := kappaLN n (b0c n) Λ
    ∃ C_H U_E V_E C : ℝ, 1 ≤ C_H ∧ 0 < U_E ∧ 0 < V_E ∧ 1 ≤ C ∧
    ∀ uIn V₀ : ℝ, |uIn| ≤ U_E → uIn < 0 → 0 < V₀ → V₀ ≤ V_E →
    ∃ ΩV rV φV : ℝ × ℝ → ℝ,
    ∃ B : ExteriorBackground 3 n Λ κ C_H uIn,
      B.domain = (toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn) ∧
      EqOn B.lapse ΩV (toUV n '' B0.regionII n Λ uIn) ∧
      EqOn B.radius rV (toUV n '' B0.regionII n Λ uIn) ∧
      EqOn B.scalar φV (toUV n '' B0.regionII n Λ uIn) ∧
    ∃ F : ExteriorAuxiliaryFamily B V₀, ∃ Ω2 r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 3 Λ (exterior uIn V₀) Ω2 r φ ∧
    localCkLimit 3 uIn V₀ F.lapse Ω2 ∧
    localCkLimit 4 uIn V₀ F.radius r ∧
    localCkLimit 3 uIn V₀ F.scalar φ ∧
    let D := exterior uIn V₀
    let I := Ico uIn 0
    let k : ℕ := 3
    let w := Elem.b0c n^2+1
    (∀ p ∈ D,
      (C⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C*|Real.log (-p.1)|) ∧
      (C⁻¹*|p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ C*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j φ p| ≤ C*|p.1|^((j:ℝ)*w-1)) ∧
      |r p+p.1/2| ≤ C*|p.1|^(w+1) ∧
      |partialU D r p+1/2| ≤ C*|p.1|^w ∧
      |partialV D r p-(κ/2)*|p.1|^(w+1)| ≤ C*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] r) p| ≤ C*|p.1|^((i:ℝ)*w+1)) ∧
      (∀ i : ℕ, i ≤ k+1 → |Cm232.mixedV I D i r p| ≤ C*|p.1|^((i:ℝ)*w)) ∧
      (C⁻¹*|p.1|^(w-1) ≤ Ω2 p ∧ Ω2 p ≤ C*|p.1|^(w-1)) ∧
      |partialU D Ω2 p| ≤ C*|p.1|^(w-2) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j (fun q => Real.log (Ω2 q)) p| ≤ C*|p.1|^((j:ℝ)*w-1))) ∧
    (∀ u₁ ∈ Ico uIn 0, ∀ p ∈ exterior u₁ V₀,
      (C⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C*|Real.log (-p.1)|) ∧
      (C⁻¹*|p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ C*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j φ p| ≤ C*|p.1|^((j:ℝ)*w-1)) ∧
      |r p+p.1/2| ≤ C*|p.1|^(w+1) ∧
      |partialU D r p+1/2| ≤ C*|p.1|^w ∧
      |partialV D r p-(κ/2)*|p.1|^(w+1)| ≤ C*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] r) p| ≤ C*|p.1|^((i:ℝ)*w+1)) ∧
      (∀ i : ℕ, i ≤ k+1 → |Cm232.mixedV I D i r p| ≤ C*|p.1|^((i:ℝ)*w)) ∧
      (C⁻¹*|p.1|^(w-1) ≤ Ω2 p ∧ Ω2 p ≤ C*|p.1|^(w-1)) ∧
      |partialU D Ω2 p| ≤ C*|p.1|^(w-2) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j (fun q => Real.log (Ω2 q)) p| ≤ C*|p.1|^((j:ℝ)*w-1))) ∧
    (∀ ε : ℝ, 0 < ε →
      let uε := -(2:ℝ)^(-(1/ε))
      uε ∈ Ico uIn 0 → ∀ V ∈ Icc 0 V₀,
      let p : ℝ × ℝ := (uε,V)
      (C⁻¹*|Real.log (-p.1)| ≤ |φ p| ∧ |φ p| ≤ C*|Real.log (-p.1)|) ∧
      (C⁻¹*|p.1|⁻¹ ≤ |partialU D φ p| ∧ |partialU D φ p| ≤ C*|p.1|⁻¹) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] φ) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j φ p| ≤ C*|p.1|^((j:ℝ)*w-1)) ∧
      |r p+p.1/2| ≤ C*|p.1|^(w+1) ∧
      |partialU D r p+1/2| ≤ C*|p.1|^w ∧
      |partialV D r p-(κ/2)*|p.1|^(w+1)| ≤ C*|p.1|^(w+1)*|p.1|^(2-Elem.b0alpha n) ∧
      (∀ i : ℕ, i ≤ k+1 → |((partialV D)^[i] r) p| ≤ C*|p.1|^((i:ℝ)*w+1)) ∧
      (∀ i : ℕ, i ≤ k+1 → |Cm232.mixedV I D i r p| ≤ C*|p.1|^((i:ℝ)*w)) ∧
      (C⁻¹*|p.1|^(w-1) ≤ Ω2 p ∧ Ω2 p ≤ C*|p.1|^(w-1)) ∧
      |partialU D Ω2 p| ≤ C*|p.1|^(w-2) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |((partialV D)^[j] (fun q => Real.log (Ω2 q))) p| ≤ C*|p.1|^((j:ℝ)*w)) ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → |Cm232.mixedV I D j (fun q => Real.log (Ω2 q)) p| ≤ C*|p.1|^((j:ℝ)*w-1))) := by
  intro κ
  obtain ⟨UH, hUH, _, _, CH, hCH, HH⟩ :=
    B0ChainARecovery.b0Hyp51_source n hn Λ hΛ
  let H := max 1 CH
  have hH : 1 ≤ H := le_max_left _ _
  have hκ : 0 < κ := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛabs : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ, kappaLN]
    positivity
  obtain ⟨UA, VA, hUA, hVA, hAux⟩ :=
    ExtOwnerD.exteriorAuxiliaryFamily_exists n 3 hn (by omega) Λ κ H hΛ hκ hH
  obtain ⟨UC, hUC, VC, hVC, hConv⟩ :=
    B0ChainANinth.b0_convergence_source n hn Λ H hΛ hH
  obtain ⟨UR, VR, C, hUR, hVR, hC, hRows⟩ :=
    ExtOwnerD.p51e3Lambda0_closed n hn Λ κ H hΛ hκ hH
  refine ⟨H, min UH (min UA (min UC UR)), min VA (min VC VR), C,
    hH, lt_min hUH (lt_min hUA (lt_min hUC hUR)), lt_min hVA (lt_min hVC hVR), hC, ?_⟩
  intro uIn V₀ hu hIn hV₀ hV
  rw [le_min_iff, le_min_iff, le_min_iff] at hu
  rw [le_min_iff, le_min_iff] at hV
  have hInH : uIn ∈ Ico (-UH) 0 := ⟨by
    have h := hu.1
    rw [abs_of_neg hIn] at h
    linarith, hIn⟩
  obtain ⟨_, _, _, ΩV, rV, φV, _, _, Ω, r, φ, hΩV, hrV, hφV, hs, hCone, hConeRows⟩ :=
    HH uIn hInH
  obtain ⟨B, hD, rfl, rfl, rfl⟩ :=
    physicalBackground_exists hn hΛ hκ hCH hIn Ω r φ hs hCone hConeRows
  obtain ⟨F⟩ := hAux uIn V₀ hIn hu.2.1 hV₀ hV.1 B
  obtain ⟨ΩE, rE, φE, hsE, hΩE, hrE, hφE, _⟩ :=
    (hConv uIn V₀ hu.2.2.1 hIn hV₀ hV.2.1 B F).2.1
  refine ⟨ΩV, rV, φV, B, hD, hΩV, hrV, hφV, F, ΩE, rE, φE,
    hsE, hΩE, hrE, hφE, ?_⟩
  obtain ⟨hAll, hRestrict, _⟩ :=
    hRows uIn V₀ hu.2.2.2 hIn hV₀ hV.2.2 B F ΩE rE φE hsE hΩE hrE hφE
  exact ⟨hAll, hRestrict, fun ε _ hε V hV' => hAll _ ⟨hε, hV'⟩⟩

end CriticalCollapse.Prio5
