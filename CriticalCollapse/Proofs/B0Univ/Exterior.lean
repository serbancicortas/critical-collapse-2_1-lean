module

public import CriticalCollapse.Proofs.B0ChainA.Ninth.ExteriorComplete
public import CriticalCollapse.Proofs.GarfProv.Bridge

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0Univ

open Set B0 Elem P51x289

private theorem exterior_eq_regionExt (uIn V0 : ℝ) :
    exterior uIn V0 = regionExt uIn V0 := by
  ext p
  exact ⟨fun hp => ⟨hp.1.1, hp.1.2, hp.2⟩, fun hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩⟩

/-- Graph node B0-IN51 (BRANCH-ZERO L.146–158):
for every supplied incoming Prop. 5.1 background construct the exterior
extension, in the exact COV binder convention. The common absolute
coefficient and the source and D6 thresholds are fixed before the cones
and before the supplied incoming background. -/
theorem b0In51_consumer_on_any_background (n : ℕ) (hn : 4 ≤ n) (Λ kappa C_H : ℝ)
    (hΛ : Λ < 0) (hkappa : 0 < kappa) (hCH : 1 ≤ C_H) :
    ∃ U Vstar CE : ℝ, 0 < U ∧ 0 < Vstar ∧ 0 < CE ∧
    U ≤ min (1 / 2) ((kappa / (4 * CE)) ^ (1 / (2 - b0alpha n))) ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∀ B : ExteriorBackground 3 n Λ kappa C_H uIn,
    ∃ O r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (regionExt uIn V0) O r phi ∧
      EqOn O B.lapse (coneC0minus uIn) ∧ EqOn r B.radius (coneC0minus uIn) ∧
      EqOn phi B.scalar (coneC0minus uIn) ∧
      ∀ p ∈ regionExt uIn V0,
        CE⁻¹ * |Real.log (-p.1)| ≤ |phi p| ∧ |phi p| ≤ CE * |Real.log (-p.1)| ∧
        CE⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) phi p| ∧
        |partialU (regionExt uIn V0) phi p| ≤ CE * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] phi) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) phi))) p| ≤
              CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ CE * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          CE * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) r p - kappa / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          CE * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ CE ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        CE⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ O p ∧ O p ≤ CE * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V0) O p| ≤ CE * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (O q))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (O q))))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) := by
  obtain ⟨Us, Vs, C, hUs, hVs, hC, hSource⟩ :=
    B0ChainANinth.b0In51_on_any_background n hn Λ kappa C_H hΛ hkappa hCH
  let CE := max C (C * (kappa / 2))
  let Uk := min (1 / 2) ((kappa / (4 * CE)) ^ (1 / (2 - b0alpha n)))
  have hCp : 0 < C := zero_lt_one.trans_le hC
  have hCCE : C ≤ CE := le_max_left _ _
  have hCE : 0 < CE := hCp.trans_le hCCE
  have hUk : 0 < Uk := lt_min (by norm_num)
    (Real.rpow_pos_of_pos (div_pos hkappa (by positivity)) _)
  refine ⟨min Us Uk, Vs, CE, lt_min hUs hUk, hVs, hCE, min_le_right _ _, ?_⟩
  intro uIn V0 hu huIn hV0 hV B
  obtain ⟨O, r, phi, hsol, hmatch, hrows⟩ :=
    hSource uIn V0 (hu.trans (min_le_left _ _)) huIn hV0 hV B
  rw [show Ico uIn 0 ×ˢ Icc 0 V0 = regionExt uIn V0 from exterior_eq_regionExt _ _]
    at hsol hrows
  refine ⟨O, r, phi, hsol, ?_, ?_, ?_, ?_⟩
  · rintro ⟨u, V⟩ ⟨hu1, hu2, rfl⟩
    exact (hmatch u ⟨hu1, hu2⟩).1
  · rintro ⟨u, V⟩ ⟨hu1, hu2, rfl⟩
    exact (hmatch u ⟨hu1, hu2⟩).2.1
  · rintro ⟨u, V⟩ ⟨hu1, hu2, rfl⟩
    exact (hmatch u ⟨hu1, hu2⟩).2.2
  · intro p hp
    obtain ⟨h1l, h1u, h2l, h2u, h3, h4, h5, h6, h7, h8, h9a, h9b,
      h10l, h10u, h11, h12, h13⟩ := hrows p hp
    have widen {x A : ℝ} (hA : 0 ≤ A) (hx : x ≤ C * A) : x ≤ CE * A :=
      hx.trans (mul_le_mul_of_nonneg_right hCCE hA)
    have lower {x A : ℝ} (hA : 0 ≤ A) (hx : C⁻¹ * A ≤ x) : CE⁻¹ * A ≤ x :=
      (mul_le_mul_of_nonneg_right (inv_anti₀ hCp hCCE) hA).trans hx
    refine ⟨lower (by positivity) h1l, widen (by positivity) h1u,
      lower (by positivity) h2l, widen (by positivity) h2u,
      fun j hj hj3 => widen (by positivity) (h3 j hj hj3),
      fun j hj hj3 => widen (by positivity) (h4 j hj hj3),
      ?_, widen (by positivity) h6, ?_,
      fun i hi => widen (by positivity) (h8 i hi), h9a.trans hCCE,
      fun i hi hi4 => widen (by positivity) (h9b i hi hi4),
      lower (by positivity) h10l, widen (by positivity) h10u,
      widen (by positivity) h11,
      fun j hj hj3 => widen (by positivity) (h12 j hj hj3),
      fun j hj hj3 => widen (by positivity) (h13 j hj hj3)⟩
    · simpa only [neg_div, sub_neg_eq_add] using widen (by positivity) h5
    · rw [abs_of_nonneg (show 0 ≤ kappa / 2 * |p.1| ^ (b0c n ^ 2 + 2) by positivity)] at h7
      calc
        _ ≤ C * (kappa / 2 * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n)) := h7
        _ = C * (kappa / 2) * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) := by ring
        _ ≤ CE * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)


/-- Graph node B0-IN51 (BRANCH-ZERO L.146–158):
the supplied fields may be any realization of the classical limit of the
supplied source auxiliary family. Agreement with that limit follows from
local C³/C⁴/C³ convergence. All source rates, the solution and trace
matching follow internally. The same absolute coefficient bounds every row. -/
theorem b0In51_on_any_source_limit (n : ℕ) (hn : 4 ≤ n) (Λ kappa C_H : ℝ)
    (hΛ : Λ < 0) (hkappa : 0 < kappa) (hCH : 1 ≤ C_H) :
    ∃ U Vstar CE : ℝ, 0 < U ∧ 0 < Vstar ∧ 0 < CE ∧
    U ≤ min (1 / 2) ((kappa / (4 * CE)) ^ (1 / (2 - b0alpha n))) ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∀ (B : ExteriorBackground 3 n Λ kappa C_H uIn) (F : ExteriorAuxiliaryFamily B V0)
      (O r phi : ℝ × ℝ → ℝ),
    localCkLimit 3 uIn V0 F.lapse O →
    localCkLimit 4 uIn V0 F.radius r →
    localCkLimit 3 uIn V0 F.scalar phi →
      IsDoubleNullSolution 3 Λ (regionExt uIn V0) O r phi ∧
      EqOn O B.lapse (coneC0minus uIn) ∧ EqOn r B.radius (coneC0minus uIn) ∧
      EqOn phi B.scalar (coneC0minus uIn) ∧
      ∀ p ∈ regionExt uIn V0,
        CE⁻¹ * |Real.log (-p.1)| ≤ |phi p| ∧ |phi p| ≤ CE * |Real.log (-p.1)| ∧
        CE⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) phi p| ∧
        |partialU (regionExt uIn V0) phi p| ≤ CE * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] phi) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) phi))) p| ≤
              CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ CE * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          CE * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) r p - kappa / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          CE * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ CE ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        CE⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ O p ∧ O p ≤ CE * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V0) O p| ≤ CE * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (O q))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (O q))))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) := by
  obtain ⟨UE, VE, CE, hUE, hVE, hCE1, hRows⟩ :=
    B0ChainARecovery.Prio5.p51e3_of_full_convergence n 3 hn (by norm_num)
      Λ kappa C_H hΛ hkappa hCH
  let w := b0c n ^ 2 + 1
  have hw : 0 < w := by dsimp [w]; positivity
  obtain ⟨UC, VC, hUC, _, hVC, _, hConv⟩ := B0ChainANinth.p53gConv_complete n 3 hn
    (by norm_num) Λ kappa C_H (w / 6) (w / 3) (w / 2) (w / 6) (2 * w / 3)
    hΛ hkappa hCH (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)
  let Uk := min (1 / 2) ((kappa / (4 * CE)) ^ (1 / (2 - b0alpha n)))
  have hCE : 0 < CE := zero_lt_one.trans_le hCE1
  have hUk : 0 < Uk := lt_min (by norm_num)
    (Real.rpow_pos_of_pos (div_pos hkappa (by positivity)) _)
  refine ⟨min (min UE UC) Uk, min VE VC, CE, lt_min (lt_min hUE hUC) hUk,
    lt_min hVE hVC, hCE, min_le_right _ _, ?_⟩
  intro uIn V0 hu huIn hV0 hV B F O r phi hOLimit hrLimit hphiLimit
  have hUEC : |uIn| ≤ min UE UC := hu.trans (min_le_left _ _)
  obtain ⟨hCauchy, hWitness, _⟩ :=
    hConv uIn V0 huIn (hUEC.trans (min_le_right _ _)) hV0
      (hV.trans (min_le_right _ _)) B F
  obtain ⟨ORef, rRef, phiRef, hSolRef, hORef, hrRef, hphiRef, hLogRef, hRefPos, hJets⟩ :=
    hWitness
  have hEqO := localCkLimit_unique hOLimit hORef
  have hEqR := localCkLimit_unique hrLimit hrRef
  have hEqPhi := localCkLimit_unique hphiLimit hphiRef
  have hSol := GarfProv.solution_congr hEqO hEqR hEqPhi hSolRef
  have hPos : ∀ p ∈ exterior uIn V0, 0 < r p := by
    intro p hp
    rw [hEqR hp]
    exact (div_pos (abs_pos.mpr hp.1.2.ne) (by norm_num)).trans_le (hRefPos p hp)
  have hMatch : ∀ u ∈ Ico uIn 0, O (u, 0) = B.lapse (u, 0) ∧
      r (u, 0) = B.radius (u, 0) ∧ phi (u, 0) = B.scalar (u, 0) := by
    intro u hu
    have hp : (u, 0) ∈ exterior uIn V0 := ⟨hu, le_rfl, hV0.le⟩
    obtain ⟨hO, hr, hphi, _⟩ := hJets u hu
    exact ⟨(hEqO hp).trans hO, (hEqR hp).trans hr, (hEqPhi hp).trans hphi⟩
  have hLog : localCkLimit 3 uIn V0 (fun ε p => Real.log (F.lapse ε p))
      (fun p => Real.log (O p)) := by
    intro ε₀ hε₀ hε₀in j hj
    have hsub : exteriorAux uIn ε₀ V0 ⊆ exterior uIn V0 :=
      fun p hp => ⟨⟨hp.1.1, hp.1.2.trans_lt (neg_neg_of_pos hε₀)⟩, hp.2⟩
    have hEqLog : EqOn (fun p => Real.log (ORef p)) (fun p => Real.log (O p))
        (exteriorAux uIn ε₀ V0) := fun p hp => congrArg Real.log (hEqO (hsub hp)).symm
    exact (hLogRef ε₀ hε₀ hε₀in j hj).congr_right (hEqLog.iteratedFDerivWithin j)
  have hMixed := B0ChainA.exterior_mixed_words huIn hV0 hSol hPos
  have h := (hRows uIn V0 (hUEC.trans (min_le_left _ _)) huIn hV0
    (hV.trans (min_le_left _ _)) B F O r phi
    ⟨hSol, hOLimit, hrLimit, hphiLimit, hLog, by
      intro ε₀ hε₀ hε₀in
      obtain ⟨C₀, hC₀, hC⟩ := hCauchy ε₀ hε₀ hε₀in
      refine ⟨C₀, hC₀, ?_⟩
      intro ε hε hεle
      dsimp only
      intro j p hp
      refine ⟨?_, ?_, ?_⟩
      · intro hj
        exact localCkLimit_rate_at hOLimit hε₀ hε₀in hj hp hε
          (fun δ hδ hδε => ((hC δ ε hδ hδε hεle j p hp).1 hj).2)
      · intro hj
        exact localCkLimit_rate_at hrLimit hε₀ hε₀in hj hp hε
          (fun δ hδ hδε => ((hC δ ε hδ hδε hεle j p hp).2.1 hj).2)
      · intro hj
        exact localCkLimit_rate_at hphiLimit hε₀ hε₀in hj hp hε
          (fun δ hδ hδε => ((hC δ ε hδ hδε hεle j p hp).2.2.1 hj).2),
      hMatch⟩).1
  simp only [exterior, add_assoc, show (1 : ℝ) + 1 = 2 by norm_num] at h
  rw [show Ico uIn 0 ×ˢ Icc 0 V0 = regionExt uIn V0 from exterior_eq_regionExt _ _]
    at h hMixed
  rw [exterior_eq_regionExt] at hSol
  refine ⟨hSol, ?_, ?_, ?_, ?_⟩
  · rintro ⟨u, V⟩ ⟨hu1, hu2, rfl⟩
    exact (hMatch u ⟨hu1, hu2⟩).1
  · rintro ⟨u, V⟩ ⟨hu1, hu2, rfl⟩
    exact (hMatch u ⟨hu1, hu2⟩).2.1
  · rintro ⟨u, V⟩ ⟨hu1, hu2, rfl⟩
    exact (hMatch u ⟨hu1, hu2⟩).2.2
  · intro p hp
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := h p hp
    refine ⟨h1.1, h1.2, h2.1, h2.2, h3, ?_, h5, h6, h7, h8, ?_, ?_,
      ?_, ?_, ?_, h12, ?_⟩
    · intro j hj hj3
      rw [← (hMixed.1 j hj hj3 p hp).1]
      exact h4 j hj hj3
    · have h0 := h9 0 (by norm_num)
      rw [hMixed.2.2 p hp] at h0
      simpa only [Nat.cast_zero, zero_mul, Real.rpow_zero, mul_one] using h0
    · intro i hi hi4
      rw [← hMixed.2.1 i hi hi4 p hp]
      exact h9 i hi4
    · simpa only [add_sub_cancel_right] using h10.1
    · simpa only [add_sub_cancel_right] using h10.2
    · rw [show b0c n ^ 2 + 1 - 2 = b0c n ^ 2 - 1 by ring] at h11
      exact h11
    · intro j hj hj3
      rw [← (hMixed.1 j hj hj3 p hp).2]
      exact h13 j hj hj3

/-- Use one choice of source constants for IN51 and each root handoff. -/
noncomputable def sourceLimitExteriorParameters
    (n : ℕ) (hn : 4 ≤ n) (Λ kappa C_H : ℝ)
    (hΛ : Λ < 0) (hkappa : 0 < kappa) (hCH : 1 ≤ C_H) : ℝ × ℝ × ℝ :=
  let h := b0In51_on_any_source_limit n hn Λ kappa C_H hΛ hkappa hCH
  (h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.choose)

/-- B0-IN51 (BRANCH-ZERO L.146–158) at the parameters used by the root. -/
theorem sourceLimitExteriorParameters_spec (n : ℕ) (hn : 4 ≤ n) (Λ kappa C_H : ℝ)
    (hΛ : Λ < 0) (hkappa : 0 < kappa) (hCH : 1 ≤ C_H) :
    let P := sourceLimitExteriorParameters n hn Λ kappa C_H hΛ hkappa hCH
    let U := P.1
    let Vstar := P.2.1
    let CE := P.2.2
    0 < U ∧ 0 < Vstar ∧ 0 < CE ∧
    U ≤ min (1 / 2) ((kappa / (4 * CE)) ^ (1 / (2 - b0alpha n))) ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∀ (B : ExteriorBackground 3 n Λ kappa C_H uIn) (F : ExteriorAuxiliaryFamily B V0)
      (O r phi : ℝ × ℝ → ℝ),
    localCkLimit 3 uIn V0 F.lapse O →
    localCkLimit 4 uIn V0 F.radius r →
    localCkLimit 3 uIn V0 F.scalar phi →
      IsDoubleNullSolution 3 Λ (regionExt uIn V0) O r phi ∧
      EqOn O B.lapse (coneC0minus uIn) ∧ EqOn r B.radius (coneC0minus uIn) ∧
      EqOn phi B.scalar (coneC0minus uIn) ∧
      ∀ p ∈ regionExt uIn V0,
        CE⁻¹ * |Real.log (-p.1)| ≤ |phi p| ∧ |phi p| ≤ CE * |Real.log (-p.1)| ∧
        CE⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) phi p| ∧
        |partialU (regionExt uIn V0) phi p| ≤ CE * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] phi) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) phi))) p| ≤
              CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ CE * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          CE * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) r p - kappa / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          CE * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ CE ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        CE⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ O p ∧ O p ≤ CE * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V0) O p| ≤ CE * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (O q))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (O q))))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) :=
  (b0In51_on_any_source_limit n hn Λ kappa C_H hΛ hkappa hCH).choose_spec.choose_spec.choose_spec

end CriticalCollapse.B0Univ
