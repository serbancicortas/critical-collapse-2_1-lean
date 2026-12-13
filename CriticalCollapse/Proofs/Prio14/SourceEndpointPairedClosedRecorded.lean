module

public import CriticalCollapse.Proofs.Prio14.SourceEndpointPairedRecorded
public import CriticalCollapse.Proofs.Elem.BN01
public import CriticalCollapse.Proofs.MiscBGB.LandedComparability

@[expose] public section
namespace CriticalCollapse.Prio14
open Set Gt36 Elem GammaCe Rrx294 NCData MiscBGB B0

/-- Graph nodes S2-AT0-E and S2-K20 (BDFAM-CLOSE §§2.3 and 2.6).
On the closed corrected strip, RR-65-4 REG upgrades the solution
from order two to order three on the same admissible range as the
pointwise estimates. Its S1 row supplies the incoming scalar estimate.
The Bondi derivatives are taken within the closed strip. -/
theorem s2_endpoint_and_paired_slopes_of_closed_recorded_inputs {n : ℕ} (hn : 4 ≤ n)
    {Lambda : ℝ} (hLambda : Lambda < 0) :
    ∃ UB > 0, ∀ (J : Type*) (c : ℝ) (eps uIn V0 : J → ℝ)
      (Dsrc : (j : J) → NonCollapsingInteriorData (uEps (eps j)) (eps j) Lambda)
      (Esrc : (j : J) → NonCollapsingExteriorData (Dsrc j)
        (epsilonSeam c Lambda (eps j)) (epsilonVSeam n c Lambda (eps j)) (V0 j)),
      c^2 = 1-1/(2*(n:ℝ)) →
      (∀ j, 0 < eps j ∧ eps j ≤ 1/16) → (∀ j, eps j < Elem.eps1 (uIn j)) →
      (∀ j, uIn j ∈ Ico (-UB) 0) →
      (∀ j, 0 ≤ V0 j) →
      (∀ j, IsDoubleNullSolution 2 Lambda
        {p : ℝ × ℝ | uIn j ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
        (Dsrc j).OmegaSq (Dsrc j).radius (Dsrc j).phi) →
      (∀ j, HasCenterData {p : ℝ × ℝ | uIn j ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
        (phiCenterLog c) (Dsrc j).OmegaSq (Dsrc j).radius (Dsrc j).phi) →
      (∀ j V, V ∈ Icc (epsilonVSeam n c Lambda (eps j)) 0 → V < 0 →
        (Esrc j).radius (uEps (eps j),V) =
          (Dsrc j).radius (Eiib299.chartW n (uEps (eps j),V))) →
      (∀ j V, V ∈ Icc (epsilonVSeam n c Lambda (eps j)) 0 → V < 0 →
        (Esrc j).OmegaSq (uEps (eps j),V) =
          (2*(n:ℝ)*|V|^(2*(n:ℝ)-1))*(Dsrc j).OmegaSq (Eiib299.chartW n (uEps (eps j),V))) →
      ∀ (Omega2e re phie : J → ℝ × ℝ → ℝ),
    let vE : J → ℝ := fun j => epsilonSeam c Lambda (eps j)
    let V : J → ℝ := fun j => epsilonVSeam n c Lambda (eps j)
    let gammaTrace : J → ℝ → ℝ := fun j x =>
      (Esrc j).OmegaSq (uEps (eps j),x)/partialV (Esrc j).domain (Esrc j).radius (uEps (eps j),x)
    let chi : J → ℝ → ℝ := fun j => stripOutgoingCoordinate (Elem.uEps (eps j)) c (eps j) (gammaTrace j)
    let Ve : J → ℝ := fun j => chi j (V j)
    let inverseChart : J → ℝ → ℝ := fun j => Function.invFunOn (chi j) (Icc (V j) 0)
    let De : J → Set (ℝ × ℝ) := fun j =>
      Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0
    ∀ (_hsol : ∀ j, IsDoubleNullSolution 2 Lambda (De j) (Omega2e j) (re j) (phie j))
      (_hS2C0 : ∃ uR Cr Cru Cg C1 epsR : ℝ,
        0 < uR ∧ 0 < Cr ∧ 0 < Cru ∧ 0 < Cg ∧ 0 < C1 ∧ 0 < epsR ∧ ∀ j,
        |uIn j| ≤ uR → eps j ≤ epsR →
        ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
          Cr⁻¹ * |p.1| ≤ re j p ∧ re j p ≤ Cr * |p.1| ∧
          |partialU (De j) (re j) p| ≤ Cru ∧
          |bondiGammabar (De j) (re j) p| ≤ Cg ∧
          |partialV (De j) (phie j) p| ≤ C1 *
            (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)))
      (_hRR654 : ∃ UG CG EG : ℝ, 0 < UG ∧ 0 < CG ∧ 0 < EG ∧
      ∀ j, |uIn j| ≤ UG → 0 < eps j → eps j < EG → eps j < Elem.eps1 (uIn j) → ContDiffOn ℝ 3 (phie j) (Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0) ∧
      ContDiffOn ℝ 3 (fun q => Real.log ((Omega2e j) q)) (Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0) ∧
      ContDiffOn ℝ 4 (re j) (Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0) ∧ ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
      CG⁻¹ * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (De j) (re j) p ∧
      partialV (De j) (re j) p ≤ CG * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
      CG⁻¹ * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ bondiGamma (De j) (Omega2e j) (re j) p ∧
      bondiGamma (De j) (Omega2e j) (re j) p ≤ CG * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
      CG⁻¹ * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ≤ (Omega2e j) p ∧
      (Omega2e j) p ≤ CG * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ∧
      |partialV (De j) (phie j) p| ≤ CG * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV (De j) (fun q => Real.log ((Omega2e j) q)) p| ≤ CG * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV (De j) (partialV (De j) (re j)) p| ≤ CG * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 3) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)) ∧
      |partialV (De j) (partialV (De j) (phie j)) p| ≤ CG * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |(inverseChart j) p.2| ^ (n - 2) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV (De j) (partialV (De j) (fun q => Real.log ((Omega2e j) q))) p| ≤ CG * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV (De j) (partialV (De j) (partialV (De j) (re j))) p| ≤ CG * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 4) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |(inverseChart j) p.2| ^ (2 * (n : ℝ) - 3)) ∧
      |partialV (De j) (partialV (De j) (partialV (De j) (phie j))) p| ≤ CG * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 3) + |(inverseChart j) p.2| ^ (n - 3) * |p.1| ^ (-1 / 2 : ℝ) + |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) * |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1)) ∧
      |partialU (De j) (phie j) p| ≤ CG * |p.1| ^ (-1 : ℝ)) ,
      ∃ U C E : ℝ, 0 < U ∧ 0 < C ∧ 0 < E ∧ ∀ j,
        |uIn j| ≤ U → eps j ≤ E →
        let S := Icc (uIn j) (uEps (eps j)) ×ˢ Icc (vE j) 0
        let Db := B0.toUV n '' B0.b0D (uIn j)
        let DbClosed := {p : ℝ × ℝ | uIn j ≤ p.1 ∧ p.1 < 0 ∧
          B0.b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
        (∀ u ∈ Icc (uIn j) (uEps (eps j)),
          (∀ q : KFamily, |q.value (De j) (Omega2e j) (re j) (phie j) (u, 0)| ≤
            C * |u| ^ (-q.weight)) ∧ |bondiGammabar (De j) (re j) (u, 0)| ≤ C) ∧
        ((fun p : ℝ × ℝ => (p.1, coordV n p.2)) '' S =
          strip2 (uIn j) (uEps (eps j)) (V j)) ∧
        ((fun p : ℝ × ℝ => (p.1, chi j (coordV n p.2))) '' S =
          strip2 (uIn j) (uEps (eps j)) (Ve j)) ∧
        ∃ Ob rb φb : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 3 Lambda DbClosed Ob rb φb ∧
          EqOn Ob (bgCommonLapse hn hLambda (uIn j)) Db ∧
          EqOn rb (bgCommonRadius hn hLambda (uIn j)) Db ∧
          EqOn φb (bgCommonScalar hn hLambda (uIn j)) Db ∧
          (0 < c → ∀ p ∈ B0.b0D (uIn j),
            Ob (B0.toUV n p) =
              (2 * (n : ℝ) * |B0.b0Vchart n p.2| ^ (2 * (n : ℝ) - 1)) * (Dsrc j).OmegaSq p ∧
            rb (B0.toUV n p) = (Dsrc j).radius p ∧
            φb (B0.toUV n p) = (Dsrc j).phi p) ∧
          ∀ (u v : ℝ), u ∈ Icc (uIn j) (uEps (eps j)) → v ∈ Icc (vE j) 0 →
            let pe := (u, chi j (coordV n v))
            let pb := (u, coordV n v)
            (∀ q : KFamily,
              |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) pe| +
                |partialV DbClosed (q.value DbClosed Ob rb φb) pb| ≤ C * |u| ^ (-12 : ℝ) ∧
              |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) pe| +
                |partialV DbClosed (q.value DbClosed Ob rb φb) pb| ≤ C * |u| ^ (-20 : ℝ) ∧
              |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) pe| +
                |partialV DbClosed (q.value DbClosed Ob rb φb) pb| ≤ C * |u| ^ (-100 : ℝ)) ∧
            |partialV (De j) (KFamily.value .radialNull (De j) (Omega2e j) (re j) (phie j)) pe| +
              |partialV DbClosed (KFamily.value .radialNull DbClosed Ob rb φb) pb| ≤
              C * |u| ^ (-8 : ℝ) := by
  obtain ⟨UB, hUB, assemble⟩ := s2_endpoint_and_paired_slopes_of_recorded_inputs hn hLambda
  obtain ⟨UV, hUV, A, hA, chart⟩ := source_coordinate_comparability n hn Lambda hLambda
  let cutoff := min (1 / 2) (min UB UV)
  refine ⟨cutoff, lt_min (by norm_num) (lt_min hUB hUV), ?_⟩
  intro J c eps uIn V0 Dsrc Esrc hcn heps hAdmissible hIn hV0 hBgSol hBgCenter
    hRadiusChart hLapseChart Omega2e re phie vE V gammaTrace chi Ve inverseChart De hSol hC0 hRR654
  have within_cutoff {U : ℝ} (h : cutoff ≤ U) (j : J) : uIn j ∈ Ico (-U) 0 :=
    ⟨(neg_le_neg h).trans (hIn j).1, (hIn j).2⟩
  have hu (j : J) : uIn j < uEps (eps j) ∧ uEps (eps j) < 0 :=
    (bn01_between_iff (hIn j).2 (by
      have hl := (within_cutoff (min_le_left _ _) j).1
      linarith) (heps j).1).2 (hAdmissible j)
  have hc' : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := by
    rw [hcn]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    field_simp
  have hComp (j : J) := chart c (eps j) (uIn j) (V0 j) hc' (heps j).1
    ((heps j).2.trans_lt (by norm_num))
    (within_cutoff ((min_le_right _ _).trans (min_le_right _ _)) j) (hu j).1.le (hV0 j)
    (Dsrc j) (Esrc j) (hBgSol j) (hBgCenter j) (hRadiusChart j) (hLapseChart j)
  have hK : 0 < A⁻¹ * (4 : ℝ) ^ (-(c ^ 2 + 2)) :=
    mul_pos (inv_pos.mpr (zero_lt_one.trans_le hA)) (by positivity)
  have hV (j : J) : V j < 0 :=
    (RrChainA.rrP_actualVSeamUnit (Dsrc j) (Esrc j) (heps j).1).1
  have hStrict (j : J) : Ve j < 0 := by
    have hm : StrictMonoOn (chi j) (Icc (V j) 0) := by
      apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
      · intro z hz
        exact (hComp j z hz).1.continuousWithinAt
      · intro z hz
        exact (hComp j z (interior_subset hz)).1.mono interior_subset
      · intro z hz
        exact hK.trans_le (hComp j z (interior_subset hz)).2.1
    rw [show (0 : ℝ) = chi j 0 from (stripOutgoingCoordinate_zero _ _ _ _).symm]
    exact hm (left_mem_Icc.mpr (hV j).le) (right_mem_Icc.mpr (hV j).le) (hV j)
  have density (j : J) : De j ⊆ closure (interior (De j)) := by
    simp only [De, interior_prod_eq, closure_prod_eq,
      closure_interior_Icc (hu j).1.ne, closure_interior_Icc (hStrict j).ne]
    exact Subset.rfl
  have hInAssembly (j : J) : uIn j ∈ Ico (-UB) 0 :=
    within_cutoff ((min_le_right _ _).trans (min_le_left _ _)) j
  obtain ⟨UG, CG, EG, hUG, hCG, hEG, rows⟩ := hRR654
  let Jgood := {j : J // |uIn j| ≤ UG ∧ eps j < EG}
  have solution (j : Jgood) :
      IsDoubleNullSolution 3 Lambda (De j.1) (Omega2e j.1) (re j.1) (phie j.1) := by
    obtain ⟨hPhi, hLog, hRadius, _⟩ :=
      rows j.1 j.2.1 (heps j.1).1 j.2.2 (hAdmissible j.1)
    obtain ⟨_, hDiff, _, _, _, hPos, hEquations⟩ := hSol j.1
    have hLapse : ContDiffOn ℝ 3 (Omega2e j.1) (De j.1) :=
      hLog.exp.congr (fun p hp => (Real.exp_log (hPos p hp)).symm)
    exact ⟨by decide, hDiff, hLapse, hRadius, hPhi, hPos, hEquations⟩
  obtain ⟨UR, Cr, Cru, Cg, C1, ER, hUR, hCr, hCru, hCg, hC1, hER, c0⟩ := hC0
  obtain ⟨U, C, E, hU, hC, hE, bounds⟩ :=
    assemble Jgood c (fun j => eps j.1) (fun j => uIn j.1) (fun j => V0 j.1)
      (fun j => Dsrc j.1) (fun j => Esrc j.1) hcn (fun j => heps j.1)
      (fun j => hAdmissible j.1) (fun j => hInAssembly j.1) (fun j => hV0 j.1)
      (fun j => hBgSol j.1) (fun j => hBgCenter j.1) (fun j => hRadiusChart j.1)
      (fun j => hLapseChart j.1) (fun j => De j.1) (fun j => Omega2e j.1)
      (fun j => re j.1) (fun j => phie j.1)
      (fun j => ⟨(hu j.1).1.le, (hu j.1).2⟩) solution
      (fun j => density j.1) (fun _ => Subset.rfl)
      ⟨UR, Cr, Cru, Cg, C1, ER, hUR, hCr, hCru, hCg, hC1, hER, fun j => c0 j.1⟩
      ⟨UG, CG, EG, hUG, hCG, hEG, fun j => rows j.1⟩
  refine ⟨min U UG, C, min E (EG / 2), lt_min hU hUG, hC, lt_min hE (half_pos hEG), ?_⟩
  intro j hc he
  let jg : Jgood :=
    ⟨j, hc.trans (min_le_right _ _), (he.trans (min_le_right _ _)).trans_lt (half_lt_self hEG)⟩
  exact bounds jg (hc.trans (min_le_left _ _)) (he.trans (min_le_left _ _))

end CriticalCollapse.Prio14
