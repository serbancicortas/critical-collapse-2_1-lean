module

public import CriticalCollapse.Proofs.LocexFrozen208.Bridge
public import CriticalCollapse.Proofs.LocexEx182.Main
public import CriticalCollapse.Proofs.LocexU203.Main

/-!
# Local existence at the centre: LOCEX-SM, #smoothness-by-induction, #uniqueness, LOCEX-PROP and
# P:local-existence-at-center-proposition

The GG-SMR result is proved in `Proofs/Smr207/`. This file states each theorem
that uses it in conditional form (`…_of_ggSmr`). Its premise `hSmr` is the GG-SMR
finite-order conclusion stated verbatim
(for every admissible radius and interval, `F ∈ C^{m+1}(J)`, `m ≥ 2`, implies
`Σ(F) ∈ C^{m+1} × C^m × C^m(Δ_J)`, for every member `Σ(F)` of the uniqueness class `𝒰_J`).
-/

@[expose] public section

namespace CriticalCollapse.LocexFrozen208

open Set Filter Topology Loc4 CentreExt SmallSet2.Unique CriticalCollapse.GtCt14
open scoped ContDiff

/-- Graph node LOCEX-SM ( L.168-178, proof §2.5 L.357-366), conditional on
GG-SMR (premise `hSmr`, the GG-SMR conclusion verbatim): for `Λ < 0`,
`κ₂ ≥ max(1, ‖F‖_{C²})`, `M̄ ≥ 4(1+|Λ|+κ₂²)`, `δ ≤ min(1, δ₁₄(M̄), (2M̄)^{-1/2})` and the
centre-data solution `Σ(F)` (any member of `𝒰_J`, LOCEX-EX), at the one fixed threshold:
for every `m ≥ 2`, `F ∈ C^{m+1}` gives `Σ(F) ∈ C^{m+1} × C^m × C^m` on the whole fixed `Δ_J`;
for `F` smooth, `Σ(F)` is `C^∞` in `(ρ,t)`, hence `(Ω², r, φ) = (e^ω, r, φ)` is `C^∞` in `(u,v)`. -/
theorem locexSm_of_ggSmr
    (hSmr : ∀ (m : ℕ) (Λ t₀ δ κ₂ Mbar : ℝ) (F : ℝ → ℝ)
      (X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)),
      2 ≤ m → Λ < 0 → 0 < δ → max 1 (fC2Norm t₀ δ F) ≤ κ₂ →
      4 * (1 + |Λ| + κ₂ ^ 2) ≤ Mbar →
      δ ≤ min 1 (min (delta14 Mbar) ((2 * Mbar) ^ (-(1 / 2 : ℝ)))) →
      ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ)) → X ∈ classUJ Λ F t₀ δ →
      ContDiffOn ℝ (m + 1 : ℕ) X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ m X.2.1 (deltaJ t₀ δ) ∧
        ContDiffOn ℝ m X.2.2 (deltaJ t₀ δ))
    {Λ t₀ δ κ₂ Mbar : ℝ} {F : ℝ → ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hκ : max 1 (fC2Norm t₀ δ F) ≤ κ₂) (hM : 4 * (1 + |Λ| + κ₂ ^ 2) ≤ Mbar)
    (hδM : δ ≤ min 1 (min (delta14 Mbar) ((2 * Mbar) ^ (-(1 / 2 : ℝ)))))
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) :
    (∀ m : ℕ, 2 ≤ m → ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ)) →
      ContDiffOn ℝ (m + 1 : ℕ) X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ m X.2.1 (deltaJ t₀ δ) ∧
        ContDiffOn ℝ m X.2.2 (deltaJ t₀ δ)) ∧
    (ContDiffOn ℝ ∞ F (Icc t₀ (t₀ + δ)) →
      ContDiffOn ℝ ∞ X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ ∞ X.2.1 (deltaJ t₀ δ) ∧
        ContDiffOn ℝ ∞ X.2.2 (deltaJ t₀ δ) ∧
        ContDiffOn ℝ ∞ (fun p => Real.exp (toNullField X.2.1 p)) (centerTriangle t₀ (t₀ + δ)) ∧
        ContDiffOn ℝ ∞ (toNullField X.1) (centerTriangle t₀ (t₀ + δ)) ∧
        ContDiffOn ℝ ∞ (toNullField X.2.2) (centerTriangle t₀ (t₀ + δ))) := by
  have hfin : ∀ m : ℕ, 2 ≤ m → ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ)) →
      ContDiffOn ℝ (m + 1 : ℕ) X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ m X.2.1 (deltaJ t₀ δ) ∧
        ContDiffOn ℝ m X.2.2 (deltaJ t₀ δ) :=
    fun m hm hF => hSmr m Λ t₀ δ κ₂ Mbar F X hm hΛ hδ hκ hM hδM hF hX
  refine ⟨hfin, fun hF => ?_⟩
  have hinf : ∀ k : ℕ, ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := fun k => by exact_mod_cast le_top
  have hall : ∀ n : ℕ, ContDiffOn ℝ n X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ n X.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ n X.2.2 (deltaJ t₀ δ) := by
    intro n
    obtain ⟨h1, h2, h3⟩ := hfin (n + 2) (by omega) (hF.of_le (hinf _))
    have hle : (n : WithTop ℕ∞) ≤ ((n + 2 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega)
    have hle' : (n : WithTop ℕ∞) ≤ ((n + 2 + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast (by omega)
    exact ⟨h1.of_le hle', h2.of_le hle, h3.of_le hle⟩
  have s1 : ContDiffOn ℝ ∞ X.1 (deltaJ t₀ δ) := contDiffOn_infty.2 fun n => (hall n).1
  have s2 : ContDiffOn ℝ ∞ X.2.1 (deltaJ t₀ δ) := contDiffOn_infty.2 fun n => (hall n).2.1
  have s3 : ContDiffOn ℝ ∞ X.2.2 (deltaJ t₀ δ) := contDiffOn_infty.2 fun n => (hall n).2.2
  have hnull : ∀ f : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ f (deltaJ t₀ δ) →
      ContDiffOn ℝ ∞ (toNullField f) (centerTriangle t₀ (t₀ + δ)) := fun f hf =>
    contDiffOn_infty.2 fun n =>
      gtCt14Uniqueness_nullRegular (hf.of_le (by exact_mod_cast le_top))
  exact ⟨s1, s2, s3, (hnull _ s2).exp, hnull _ s1, hnull _ s3⟩

/-- Graph node P:local-existence-at-center-proposition#smoothness-by-induction (arXiv v1 L.908;
proof L.357-366), conditional on GG-SMR (premise `hSmr`, verbatim): the
solution from the iteration (the `𝒰_J` member `Σ(F)` of LOCEX-EX, at the reviewed threshold)
with smooth datum is smooth in `D_{u_in,v_0}`: `(Ω², r, φ) = (e^ω, r, φ)` is `C^∞` on the closed
centre triangle. -/
theorem localExistenceAtCenter_smoothnessByInduction_of_ggSmr
    (hSmr : ∀ (m : ℕ) (Λ t₀ δ κ₂ Mbar : ℝ) (F : ℝ → ℝ)
      (X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)),
      2 ≤ m → Λ < 0 → 0 < δ → max 1 (fC2Norm t₀ δ F) ≤ κ₂ →
      4 * (1 + |Λ| + κ₂ ^ 2) ≤ Mbar →
      δ ≤ min 1 (min (delta14 Mbar) ((2 * Mbar) ^ (-(1 / 2 : ℝ)))) →
      ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ)) → X ∈ classUJ Λ F t₀ δ →
      ContDiffOn ℝ (m + 1 : ℕ) X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ m X.2.1 (deltaJ t₀ δ) ∧
        ContDiffOn ℝ m X.2.2 (deltaJ t₀ δ))
    {Λ t₀ δ κ₂ Mbar : ℝ} {F : ℝ → ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hκ : max 1 (fC2Norm t₀ δ F) ≤ κ₂) (hM : 4 * (1 + |Λ| + κ₂ ^ 2) ≤ Mbar)
    (hδM : δ ≤ min 1 (min (delta14 Mbar) ((2 * Mbar) ^ (-(1 / 2 : ℝ)))))
    (hF : ContDiffOn ℝ ∞ F (Icc t₀ (t₀ + δ)))
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) :
    ContDiffOn ℝ ∞ (fun p => Real.exp (toNullField X.2.1 p)) (centerTriangle t₀ (t₀ + δ)) ∧
      ContDiffOn ℝ ∞ (toNullField X.1) (centerTriangle t₀ (t₀ + δ)) ∧
      ContDiffOn ℝ ∞ (toNullField X.2.2) (centerTriangle t₀ (t₀ + δ)) :=
  ((locexSm_of_ggSmr hSmr hΛ hδ hκ hM hδM hX).2 hF).2.2.2

/-- Graph node P:local-existence-at-center-proposition#uniqueness (arXiv v1 L.886, L.833; proof
 L.368-380, via LOCEX-U): two paper-class `C²` solutions (`Ω² ∈ C²`
positive, `r ∈ C³`, `φ ∈ C²`, the three wave equations on `D`, centre normalized, the same
centre datum `φΓ`) on `D_{u_in,v_0}`, `v_0 - u_in` within the reviewed GT-CT-14 threshold,
coincide on `D`. -/
theorem localExistenceAtCenter_uniqueness {Λ t₀ δ Mbar : ℝ} {F : ℝ → ℝ}
    (hΛ : Λ < 0) (hδ : 0 < δ)
    (hM : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ Mbar)
    (hδM : δ ≤ delta14 Mbar)
    (X Y : LocexU203.PaperCentreSolution Λ t₀ (t₀ + δ) F) :
    EqOn X.lapse Y.lapse (centreTriangle t₀ (t₀ + δ)) ∧
    EqOn X.radius Y.radius (centreTriangle t₀ (t₀ + δ)) ∧
    EqOn X.scalar Y.scalar (centreTriangle t₀ (t₀ + δ)) :=
  LocexU203.locexU hΛ hδ hM hδM X Y

/-- Assembly core for LOCEX-PROP ( L.439-462) on one fixed triangle
`D = D_{t₀, t₀+δ}`, conditional on GG-SMR (premise `hSmr`, verbatim): given the reviewed
admissible radius and threshold and `F` smooth at every centre time, there is a solution of all
five equations, smooth in every order, with the Definition 2.4 centre data `F`, unique among the
paper-class `C²` solutions, with `r ≥ (v-u)/2` and `m = 0` on `Γ`. -/
theorem locexProp_core_of_ggSmr
    (hSmr : ∀ (m : ℕ) (Λ t₀ δ κ₂ Mbar : ℝ) (F : ℝ → ℝ)
      (X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)),
      2 ≤ m → Λ < 0 → 0 < δ → max 1 (fC2Norm t₀ δ F) ≤ κ₂ →
      4 * (1 + |Λ| + κ₂ ^ 2) ≤ Mbar →
      δ ≤ min 1 (min (delta14 Mbar) ((2 * Mbar) ^ (-(1 / 2 : ℝ)))) →
      ContDiffOn ℝ (m + 1 : ℕ) F (Icc t₀ (t₀ + δ)) → X ∈ classUJ Λ F t₀ δ →
      ContDiffOn ℝ (m + 1 : ℕ) X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ m X.2.1 (deltaJ t₀ δ) ∧
        ContDiffOn ℝ m X.2.2 (deltaJ t₀ δ))
    {Λ t₀ δ κ₂ Mbar : ℝ} {F : ℝ → ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    (hFat : ∀ t ∈ Icc t₀ (t₀ + δ), ContDiffAt ℝ ∞ F t)
    (hκ : max 1 (fC2Norm t₀ δ F) ≤ κ₂) (hM : 4 * (1 + |Λ| + κ₂ ^ 2) ≤ Mbar)
    (hδM : δ ≤ min 1 (min (delta14 Mbar) ((2 * Mbar) ^ (-(1 / 2 : ℝ))))) :
    ∃ Ω2 r φ : ℝ × ℝ → ℝ,
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centerTriangle t₀ (t₀ + δ)) Ω2 r φ) ∧
      HasCenterData (centerTriangle t₀ (t₀ + δ)) F Ω2 r φ ∧
      (∀ Y : LocexU203.PaperCentreSolution Λ t₀ (t₀ + δ) F,
        EqOn Y.lapse Ω2 (centerTriangle t₀ (t₀ + δ)) ∧
        EqOn Y.radius r (centerTriangle t₀ (t₀ + δ)) ∧
        EqOn Y.scalar φ (centerTriangle t₀ (t₀ + δ))) ∧
      (∀ p ∈ centerTriangle t₀ (t₀ + δ), (p.2 - p.1) / 2 ≤ r p) ∧
      (∀ t ∈ Icc t₀ (t₀ + δ), hawkingMass Λ (centerTriangle t₀ (t₀ + δ)) Ω2 r (t, t) = 0) := by
  have hab : t₀ < t₀ + δ := by linarith
  have hFinf : ContDiffOn ℝ ∞ F (Icc t₀ (t₀ + δ)) := fun t ht => (hFat t ht).contDiffWithinAt
  have hinf : ∀ k : ℕ, ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := fun k => by exact_mod_cast le_top
  have hF2 : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ)) := hFinf.of_le (by exact_mod_cast hinf 2)
  have hFd : ∀ t ∈ Icc t₀ (t₀ + δ), DifferentiableAt ℝ F t := fun t ht =>
    (hFat t ht).differentiableAt (by simp)
  have hn0 := fC2Norm_nonneg t₀ δ F
  have hnκ : fC2Norm t₀ δ F ≤ κ₂ := (le_max_right _ _).trans hκ
  have hsq : fC2Norm t₀ δ F ^ 2 ≤ κ₂ ^ 2 := pow_le_pow_left₀ hn0 hnκ 2
  have hMF : 4 * (1 + |Λ| + fC2Norm t₀ δ F ^ 2) ≤ Mbar := by linarith
  have hδ1 : δ ≤ min 1 (delta14 Mbar) :=
    le_min (hδM.trans (min_le_left _ _)) (hδM.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδ14 : δ ≤ delta14 Mbar := hδ1.trans (min_le_right _ _)
  -- existence: LOCEX-EX
  obtain ⟨S, hS, -, -⟩ := LocexEx182.locexEx hΛ hδ hF2 hMF hδ1
  obtain ⟨-, hX, -, -, hmass, -, -⟩ := hS F hF2 hMF
  set X := S F
  -- smoothness: LOCEX-SM
  obtain ⟨s1, s2, s3, -⟩ := (locexSm_of_ggSmr hSmr hΛ hδ hκ hM hδM hX).2 hFinf
  have hsol := isDoubleNullSolution_of_classUJ hΛ hδ hX ⟨s1, s2, s3⟩
  have hcd := hasCenterData_of_classUJ hΛ hδ hX hFd
  refine ⟨_, _, _, hsol, hcd, fun Y => ?_, ?_, hmass⟩
  · have hsm : ∀ u : ℝ, (u, u) ∈ centerTriangle t₀ (t₀ + δ) → ContDiffAt ℝ ∞ F u :=
      fun u hu => hFat u ⟨hu.1, hu.2.2⟩
    let Z : LocexU203.PaperCentreSolution Λ t₀ (t₀ + δ) F :=
      { lapse := fun p => Real.exp (toNullField X.2.1 p)
        radius := toNullField X.1
        scalar := toNullField X.2.2
        wave := GT03.IsDoubleNullWaveSystem.of_isDoubleNullSolution (hsol 2 le_rfl)
        normalized := isCenterNormalized_of_hasCenterData hcd
        data := model2HasCenterData_of_hasCenterData hcd hsm }
    exact LocexU203.locexU hΛ hδ hMF hδ14 Y Z
  · -- LOCEX-POS
    have h2 := hsol 2 le_rfl
    obtain ⟨-, hD, hΩc, hrc, -, hpos, heq⟩ := h2
    have hpos' := LocPos.locexPos (a := t₀) (b := t₀ + δ) (Λ := Λ)
      (hrc.of_le (by exact_mod_cast (by omega : 2 ≤ 2 + 1))) hΛ.le hΩc.continuousOn
      (fun p hp => (hpos p hp).le) (fun p hp => (heq p hp).2.1)
      (fun s hs => (hcd.1 (s, s) ⟨hs.1, le_rfl, hs.2⟩).2.2 rfl)
      (fun s hs => (hcd.2 (s, s) ⟨hs.1, le_rfl, hs.2⟩ rfl).1)
    exact fun p hp => (hpos' p hp).2.1

end CriticalCollapse.LocexFrozen208
