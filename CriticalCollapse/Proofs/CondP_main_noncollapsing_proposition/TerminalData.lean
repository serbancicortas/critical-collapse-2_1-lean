module

public import CriticalCollapse.Proofs.BnChainB.FullOutgoingIntegral
public import CriticalCollapse.Proofs.P66ExtB.WholeConeData
public import CriticalCollapse.Proofs.Rrx294.RenormalizedLapse
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.Geometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 B0x287 DoubleNull Elem GammaCe

set_option autoImplicit false

/-- The strip-two witness prescribes the lapse on the entire terminal cone
in the form required by the exterior interface. The negative branch follows
from its normalized ODE, and the branch from the seam to `V₀` follows from
the exterior carrier's cone constraint and matching data. -/
theorem mainNoncollapsing_terminalData {n : ℕ} (hn : 4 ≤ n)
    {Λ a t V₀ v Vε ε : ℝ} (ha : a < 0) (ht : t ∈ Ico a 0) (hV₀ : 0 < V₀)
    {Ω r φ : ℝ × ℝ → ℝ} {O G : ℝ → ℝ}
    (hPaper : IsDoubleNullSolution 3 Λ (b0D a) (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n))
    (hFull : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ)
    (hCentre : HasCenterData (b0D a) (phiCenterLog (b0c n))
      (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n))
    (hSlope : ∀ p ∈ b0D a, 0 < partialV (b0D a) (r ∘ toUV n) p)
    (hO : ∀ x ∈ Ico t 0, 0 < O x) (hO0 : O t = 1)
    (hODE : ∀ x ∈ Ico t 0, HasDerivWithinAt (fun s => Real.log (O s))
      (Eps290.interiorLapseCoefficient t ε (fun s => r (t, b0Vchart n s))
        (fun s => φ (t, b0Vchart n s)) x) (Ico t 0) x)
    (hNeg : ∀ V ∈ Ico (b0VGamma n t) 0,
      G V = 2 * (n : ℝ) * |V| ^ ((2 * n - 1 : ℕ) : ℝ) * O (inverseOutgoingChart n V))
    {D : NonCollapsingInteriorData t ε Λ} (E : NonCollapsingExteriorData D v Vε V₀)
    (hVε : Vε < 0) (hDomain : E.domain = b0P n a V₀)
    (hΩ : E.OmegaSq = Ω) (hr : E.radius = r)
    (hTrace : ∀ V ∈ Icc Vε V₀, G V = E.OmegaEpsSq (t, V)) :
    ∀ V ∈ Icc (b0VGamma n t) V₀,
      let s := partialV (b0P n a V₀) r (t, V)
      let γ := Gt36.bondiGamma (b0P n a V₀) Ω r (t, V)
      G V = (2 : ℝ) ^ (ε * (2 - ε)) * γ ^ ((1 - ε) ^ 2) * s := by
  have hCone : ∀ x ∈ Ico t 0, (t, x) ∈ b0D a := fun _ hx => ⟨ht.1, hx.1, hx.2⟩
  have hAtCentre := hCentre.2 (t, t) (hCone t ⟨le_rfl, ht.2⟩) rfl
  have hLog := BnChainA.bn02_interior_lapse_formula hPaper hCone
    (fun x hx => hSlope _ (hCone x hx)) hAtCentre.2.2.2.2.1 hAtCentre.1 hO hO0 hODE
  intro V hV s γ
  have hBgPos : 0 < Ω (t, V) := hFull.2.2.2.2.2.1 _ ⟨ht.1, ht.2, hV.1, hV.2⟩
  have hLapse : 0 < s ∧ 0 < G V ∧
      Real.log (G V / s) = (1 - ε) ^ 2 * Real.log γ + ε * (2 - ε) * Real.log 2 := by
    by_cases hSide : Vε ≤ V
    · have hRight : V ∈ Icc Vε V₀ := ⟨hSide, hV.2⟩
      have hs := E.dRadius_pos V hRight
      have hG := E.solutionEps.2.2.2.2.2.1 _ (E.coneEps V hRight)
      have h := gammaFormulaOnCEps_exterior E V hRight
      rw [E.dRadius_eq hRight, hDomain, hr, hΩ, ← hTrace V hRight] at h
      rw [hDomain, hr] at hs
      exact ⟨hs, hTrace V hRight ▸ hG, h⟩
    · have hVneg := (lt_of_not_ge hSide).trans hVε
      have hLeft : V ∈ Ico (b0VGamma n t) 0 := ⟨hV.1, hVneg⟩
      have hn₁ : 1 ≤ n := by omega
      let x := b0vOfV n V
      have hxNeg : x < 0 := b0vOfV_neg hVneg
      have hChart : b0Vchart n x = V := b0Vchart_b0vOfV hn₁ hVneg
      have hxLower : t ≤ x := by
        apply (b0Vchart_le_iff hn₁ ht.2 hxNeg).mp
        rw [hChart]
        exact hV.1
      have hx : x ∈ Ico t 0 := ⟨hxLower, hxNeg⟩
      have hJ := (CovRootA.centreChartJacobian hn hxNeg).1
      have hPullback := (B0ChainB.paperChart_solutionAndPartialV hn ha hV₀ hFull).2
        (t, x) (hCone x hx)
      have hPositive : 0 < partialV (b0D a) (fun q => r (toUV n q)) (t, x) :=
        hSlope _ (hCone x hx)
      rw [hPullback] at hPositive
      have hs : 0 < s := by
        apply (div_pos_iff_of_pos_right hJ).mp
        simpa only [toUV, hChart, s] using hPositive
      have hG : 0 < G V := by
        rw [hNeg V hLeft, inverseOutgoingChart_eq_b0vOfV]
        exact mul_pos (mul_pos (mul_pos two_pos (by exact_mod_cast (show 0 < n by omega)))
          (Real.rpow_pos_of_pos (abs_pos.mpr hVneg.ne) _)) (hO x hx)
      have h := P66ExtB.coneLogQuotient_from_paper_chart hn ha hV₀ hFull ht hLog V hLeft
      exact ⟨hs, hG, hNeg V hLeft ▸ h⟩
  obtain ⟨hs, hG, hLogG⟩ := hLapse
  have hγ : 0 < γ := div_pos hBgPos hs
  have hTwo : 0 < (2 : ℝ) := two_pos
  have hEq : G V / s = (2 : ℝ) ^ (ε * (2 - ε)) * γ ^ ((1 - ε) ^ 2) := by
    apply Real.log_injOn_pos (div_pos hG hs)
      (mul_pos (Real.rpow_pos_of_pos hTwo _) (Real.rpow_pos_of_pos hγ _))
    rw [hLogG, Real.log_mul (Real.rpow_pos_of_pos hTwo _).ne'
      (Real.rpow_pos_of_pos hγ _).ne', Real.log_rpow hTwo, Real.log_rpow hγ, add_comm]
  exact (div_eq_iff hs.ne').mp hEq

/-- On the corrected full cone the frozen outgoing map is a diffeomorphism.
The perturbed seam is an interior label of this cone, so the derivative
in the frozen matching clause is its ordinary derivative. -/
theorem mainNoncollapsing_terminalChart {n : ℕ} (hn : 4 ≤ n)
    {Λ a V₀ κ ε Vε : ℝ} (hΛ : Λ < 0) (ha : a < 0) (hV₀ : 0 < V₀)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hFull : IsDoubleNullSolution 3 Λ (b0P n a V₀) Ω r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω) (b0D a) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D a) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D a)) ∧
      ∀ u ∈ Ico a 0, r (u, b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n a V₀) Ω r (u, b0VGamma n u) = 0 ∧
        φ (u, b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n a V₀) r (u, b0VGamma n u) /
          (2 * (n : ℝ) * |b0VGamma n u| ^ (2 * (n : ℝ) - 1)) = 1 / 2)
    (hExt : ∀ p ∈ regionExt a V₀,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt a V₀) r p ∧
        0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2))
    (ht : uEpsVal ε ∈ Ico a 0) (hSeam : Vε ∈ Ioo (coordV n (uEpsVal ε)) V₀) :
    let P := {p : ℝ × ℝ | a ≤ p.1 ∧ p.1 < 0 ∧ coordV n p.1 ≤ p.2 ∧ p.2 ≤ V₀}
    let t := uEpsVal ε
    let I := Icc (coordV n t) V₀
    let F := tildeVMap P (b0c n) t ε Ω r
    let j := fun V => (2 * |t| ^ (b0c n ^ 2) /
      (Ω (t, V) / partialV P r (t, V))) ^ (ε * (2 - ε))
    IsIncrDiffeoOn 4 F (Function.invFunOn F I) I (Icc (F (coordV n t)) (F V₀)) ∧
    EqOn F (BnChainA.bnTildeV n a V₀ Ω r ε) (Icc 0 V₀) ∧
    HasDerivAt F (j Vε) Vε ∧ 0 < j Vε ∧
    IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc Vε V₀))
      (Icc Vε V₀) (Icc (F Vε) (F V₀)) := by
  intro P t I F j
  obtain ⟨hF, hJ, hEq, _⟩ := BnChainB.bncdCH_full_outgoing_integral hn hΛ ha hV₀ hFull hExt ht
  have hF' : IsIncrDiffeoOn 4 F (Function.invFunOn F I) I
      (Icc (F (coordV n t)) (F V₀)) := hF
  have hJ' : ∀ V ∈ I, derivWithin F I V = j V := hJ
  have hMem : Vε ∈ I := Ioo_subset_Icc_self hSeam
  have hDiff := hF'.contDiffOn.differentiableOn (by norm_num) Vε hMem
  have hDeriv := hDiff.hasDerivWithinAt
  rw [hJ' Vε hMem] at hDeriv
  refine ⟨hF', hEq, hDeriv.hasDerivAt ?_, ?_, ?_⟩
  · exact Filter.mem_of_superset (Ioo_mem_nhds hSeam.1 hSeam.2) Ioo_subset_Icc_self
  · rw [← hJ' Vε hMem]
    exact hF'.derivWithin_pos (by norm_num) hMem
  · have hSub : Icc Vε V₀ ⊆ I := Icc_subset_Icc hSeam.1.le le_rfl
    have hSmooth := hF'.contDiffOn.mono hSub
    have hMono := hF'.strictMonoOn.mono hSub
    have hDiff := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
      (show (Icc Vε V₀).Nontrivial from
        ⟨Vε, ⟨le_rfl, hSeam.2.le⟩, V₀, ⟨hSeam.2.le, le_rfl⟩, hSeam.2.ne⟩)
      hSmooth (by norm_num) (fun V hV => by
        have hd := (hF'.contDiffOn.differentiableOn (by norm_num) V (hSub hV)).hasDerivWithinAt
        rw [(hd.mono hSub).derivWithin (uniqueDiffOn_Icc hSeam.2 _ hV)]
        exact hF'.derivWithin_pos (by norm_num) (hSub hV))
    rw [hSmooth.continuousOn.image_Icc_of_monotoneOn hSeam.2.le hMono.monotoneOn] at hDiff
    exact hDiff

end CriticalCollapse.Cond
