module

public import CriticalCollapse.Proofs.MiscBGB.S2EndpointRecordedContract
public import CriticalCollapse.Proofs.MiscBGB.SecondStripSlopeRecordedContracts
public import CriticalCollapse.Proofs.Prio14.SourceStripRanges
public import CriticalCollapse.Proofs.Prio14.StandingBackground

@[expose] public section
namespace CriticalCollapse.Prio14
open Set Gt36 Elem GammaCe Rrx294 NCData MiscBGB B0

/-- Graph nodes S2-AT0-E and S2-K20 (BDFAM-CLOSE §§2.3 and 2.6).
The two recorded predecessor packages give all endpoint bounds and paired
slope estimates in the prescribed charts. The incoming scalar estimate
is S1 of RR-65-4 (STRIP2-CLOSE §4.2). -/
theorem s2_endpoint_and_paired_slopes_of_recorded_inputs {n : ℕ} (hn : 4 ≤ n)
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
      ∀ (De : J → Set (ℝ × ℝ)) (Omega2e re phie : J → ℝ × ℝ → ℝ),
    let vE : J → ℝ := fun j => epsilonSeam c Lambda (eps j)
    let V : J → ℝ := fun j => epsilonVSeam n c Lambda (eps j)
    let gammaTrace : J → ℝ → ℝ := fun j x =>
      (Esrc j).OmegaSq (uEps (eps j),x)/partialV (Esrc j).domain (Esrc j).radius (uEps (eps j),x)
    let chi : J → ℝ → ℝ := fun j => stripOutgoingCoordinate (Elem.uEps (eps j)) c (eps j) (gammaTrace j)
    let Ve : J → ℝ := fun j => chi j (V j)
    let inverseChart : J → ℝ → ℝ := fun j => Function.invFunOn (chi j) (Icc (V j) 0)
    ∀ (_hu : ∀ j, uIn j ≤ Elem.uEps (eps j) ∧ Elem.uEps (eps j) < 0)
      (_hsol : ∀ j, IsDoubleNullSolution 3 Lambda (De j) (Omega2e j) (re j) (phie j))
      (_hi : ∀ j, De j ⊆ closure (interior (De j)))
      (_hDomain : ∀ j, Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0 ⊆ De j)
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
  obtain ⟨UP, hUP, _, _, paired⟩ := s2K20_of_recorded_predecessors hn hLambda
  obtain ⟨UV, hUV, A, hA, chart⟩ := source_coordinate_comparability n hn Lambda hLambda
  let UB := min UP (min UV (bgSourceCutoff hn hLambda))
  refine ⟨UB, lt_min hUP (lt_min hUV (bgSourceCutoff_pos hn hLambda)), ?_⟩
  intro J c eps uIn V0 Dsrc Esrc hcn heps hAdmissible huCut hV0 hBgSol hBgCenter
    hRadiusChart hLapseChart De Omega2e re phie vE V gammaTrace chi Ve inverseChart
    hu hsol hi hDomain hS2C0 hRR654
  have cut {U : ℝ} (h : UB ≤ U) (j : J) : uIn j ∈ Ico (-U) 0 :=
    ⟨(neg_le_neg h).trans (huCut j).1, (huCut j).2⟩
  have hcn' : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n) := by
    rw [hcn]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    field_simp
  have hComp (j : J) := chart c (eps j) (uIn j) (V0 j) hcn' (heps j).1
    ((heps j).2.trans_lt (by norm_num))
    (cut ((min_le_right _ _).trans (min_le_left _ _)) j) (hu j).1 (hV0 j)
    (Dsrc j) (Esrc j) (hBgSol j) (hBgCenter j) (hRadiusChart j) (hLapseChart j)
  have hK : 0 < A⁻¹ * (4 : ℝ) ^ (-(c ^ 2 + 2)) :=
    mul_pos (inv_pos.mpr (zero_lt_one.trans_le hA)) (by positivity)
  have hV (j : J) : V j < 0 :=
    (RrChainA.rrP_actualVSeamUnit (Dsrc j) (Esrc j) (heps j).1).1
  have hMono (j : J) : StrictMonoOn (chi j) (Icc (V j) 0) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    · intro t ht
      exact (hComp j t ht).1.continuousWithinAt
    · intro t ht
      exact (hComp j t (interior_subset ht)).1.mono interior_subset
    · intro t ht
      exact hK.trans_le (hComp j t (interior_subset ht)).2.1
  have hInverse (j : J) :=
    stripOutgoingCoordinate_inverse_of_jacobian
      (c := c) (eps := eps j) (gamma := gammaTrace j) (hV j).le hK
      (fun t ht => ⟨(hComp j t ht).1, (hComp j t ht).2.1⟩)
  have normalize (j : J) (w : ℝ) : closedStripInverse (inverseChart j) w = inverseChart j w := by
    by_cases hw : w = 0
    · subst w
      simpa only [closedStripInverse, ite_true] using (hInverse j).2.1.symm
    · simp [closedStripInverse, hw]
  obtain ⟨UE, CE, EE, hUE, hCE, hEE, endpoint⟩ :=
    s2At0E_of_recorded_predecessors (inverseInterior := inverseChart) hn
      (fun j => ⟨(heps j).1, hAdmissible j⟩) hu (fun j => (hInverse j).1)
      hsol hi hDomain hS2C0 (by
        obtain ⟨UG, CG, EG, hUG, hCG, hEG, rows⟩ := hRR654
        refine ⟨UG, CG, EG, hUG, hCG, hEG, ?_⟩
        intro j hj he heG heOne
        obtain ⟨hPhi, hLog, hRadius, hPoint⟩ := rows j hj he heG heOne
        refine ⟨hPhi, hLog, hRadius, ?_⟩
        intro p hp
        dsimp only
        rw [normalize j p.2]
        exact hPoint p hp)
  obtain ⟨US, CS, ES, hUS, hCS, hES, slopes⟩ :=
    paired J c eps uIn V0 Dsrc Esrc hcn heps hAdmissible (cut (min_le_left _ _))
      hV0 hBgSol hBgCenter hRadiusChart hLapseChart De Omega2e re phie
      hu hsol hi hDomain hS2C0 hRR654
  have hc : c ≠ 0 := by
    intro hc0
    have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos : 0 < (2 * (n : ℝ) - 1) / (2 * n) := div_pos (by linarith) (by linarith)
    rw [← hcn', hc0] at hpos
    norm_num at hpos
  refine ⟨min UE US, max CE CS, min EE ES, lt_min hUE hUS,
    hCE.trans_le (le_max_left _ _), lt_min hEE hES, ?_⟩
  intro j hj hE S Db DbClosed
  have hv : vE j < 0 :=
    vCurveEps_neg c Lambda (eps j) _ hLambda
      (mul_ne_zero (by linarith only [(heps j).2]) hc) (hu j).2
  have hRanges := source_strip_ranges_of_jacobian (by omega : 1 ≤ n)
    (gamma := gammaTrace j) (uE := uEps (eps j)) (c := c) (eps := eps j)
    hv hK (fun t ht => ⟨(hComp j t ht).1, (hComp j t ht).2.1, (hComp j t ht).2.2.1⟩)
    (uIn j) (uEps (eps j))
  have hEnd := endpoint j (hj.trans (min_le_left _ _)) (hE.trans (min_le_left _ _))
  obtain ⟨Ob, rb, φb, hBsol, hOb, hrb, hφb, hSlope⟩ :=
    slopes j (hj.trans (min_le_right _ _)) (heps j).1 (hE.trans (min_le_right _ _))
  refine ⟨?_, hRanges.1, hRanges.2, Ob, rb, φb, hBsol, hOb, hrb, hφb, ?_, ?_⟩
  · intro u hu'
    exact ⟨fun q => (hEnd u hu').1 q |>.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      (hEnd u hu').2.trans (le_max_left _ _)⟩
  · intro hc' p hp
    have hm : B0.toUV n p ∈ Db := ⟨p, hp, rfl⟩
    have H := s2_background_chart_agrees_with_centre_data hn hLambda hc' hcn
      (cut ((min_le_right _ _).trans (min_le_right _ _)) j) (hBgSol j) (hBgCenter j) p hp
    exact ⟨(hOb hm).trans H.1, (hrb hm).trans H.2.1, (hφb hm).trans H.2.2⟩
  · intro u v hu' hv'
    have hV' : coordV n v ∈ Icc (V j) 0 := by
      have hb : (u, coordV n v) ∈ strip2 (uIn j) (uEps (eps j)) (V j) :=
        hRanges.1 ▸ ⟨(u,v), ⟨hu', hv'⟩, rfl⟩
      exact (strip2_eq_prod _ _ _ ▸ hb).2
    have hp : (u, chi j (coordV n v)) ∈ Icc (uIn j) (uEps (eps j)) ×ˢ Icc (Ve j) 0 := by
      have hImage : (fun p : ℝ × ℝ => (p.1, chi j (coordV n p.2))) '' S =
          strip2 (uIn j) (uEps (eps j)) (Ve j) := hRanges.2
      rw [← strip2_eq_prod, ← hImage]
      exact ⟨(u, v), ⟨hu', hv'⟩, rfl⟩
    have hLeft : inverseChart j (chi j (coordV n v)) = coordV n v :=
      (hMono j).injOn.leftInvOn_invFunOn hV'
    have H := hSlope (u, chi j (coordV n v)) hp
    dsimp only at H ⊢
    dsimp only [inverseChart, chi, gammaTrace, V] at hLeft
    rw [show Function.invFunOn (stripOutgoingCoordinate (uEps (eps j)) c (eps j)
      (fun x => (Esrc j).OmegaSq (uEps (eps j), x) /
        partialV (Esrc j).domain (Esrc j).radius (uEps (eps j), x)))
      (Icc (epsilonVSeam n c Lambda (eps j)) 0)
      (chi j (coordV n v)) = coordV n v from hLeft] at H
    exact ⟨fun q => ⟨(H.1 q).1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
      (H.1 q).2.1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)),
      (H.1 q).2.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩,
      H.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end CriticalCollapse.Prio14
