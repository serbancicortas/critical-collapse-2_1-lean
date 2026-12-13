module

public import CriticalCollapse.Proofs.MiscBGB.SecondStripPairSourceWidth
public import CriticalCollapse.Proofs.MiscBGB.PositiveGeometryEnlarge

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Gt36 Elem GammaCe Rrx294 RrChainC B0 NCData

/-- Graph node S2-K20 (BDFAM-CLOSE sections 2.1--2.3 and 2.6).
The combined S2-C0 predecessor includes G1. The full RR-65-4 predecessor
retains its own thresholds, coefficient, REG, every G0--G4 row, S1,
and both lapse rows. Only internal projections use the analytic cores.
The selected background, seam widths and coordinate comparison are internal. -/
theorem s2K20_of_full_source_predecessors {n : ℕ} (hn : 4 ≤ n)
    {Lambda : ℝ} (hLambda : Lambda < 0) :
    ∃ UB > 0, ∃ At ≥ (1:ℝ), ∀ (J : Type*) (c : ℝ) (eps uIn V0 : J → ℝ)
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
    let V : J → ℝ := fun j => epsilonVSeam n c Lambda (eps j)
    let gammaTrace : J → ℝ → ℝ := fun j x =>
      (Esrc j).OmegaSq (uEps (eps j),x)/partialV (Esrc j).domain (Esrc j).radius (uEps (eps j),x)
    let chi : J → ℝ → ℝ := fun j => stripOutgoingCoordinate (Elem.uEps (eps j)) c (eps j) (gammaTrace j)
    let Ve : J → ℝ := fun j => chi j (V j)
    let inverseChart : J → ℝ → ℝ := fun j => Function.invFunOn (chi j) (Icc (V j) 0)
    ∀ (hu : ∀ j, uIn j ≤ Elem.uEps (eps j) ∧ Elem.uEps (eps j) < 0)
      (hsol : ∀ j, IsDoubleNullSolution 3 Lambda (De j) (Omega2e j) (re j) (phie j))
      (hi : ∀ j, De j ⊆ closure (interior (De j)))
      (hDomain : ∀ j, Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0 ⊆ De j)
      (hS2C0 : ∃ uR Cr Cru Cg Cn C1 epsR : ℝ,
        0 < uR ∧ 0 < Cr ∧ 0 < Cru ∧ 0 < Cg ∧ 0 < Cn ∧ 0 < C1 ∧ 0 < epsR ∧ ∀ j,
        |uIn j| ≤ uR → eps j ≤ epsR →
        ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
          Cr⁻¹ * |p.1| ≤ re j p ∧ re j p ≤ Cr * |p.1| ∧
          |partialU (De j) (re j) p| ≤ Cru ∧
          |bondiGammabar (De j) (re j) p| ≤ Cg ∧
          |partialU (De j) (phie j) p| ≤ Cn * |p.1| ^ (-1 : ℝ) ∧
          |partialV (De j) (phie j) p| ≤ C1 *
            (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)))
      (hRR654 : ∃ UG CG EG : ℝ, 0 < UG ∧ 0 < CG ∧ 0 < EG ∧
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
        |uIn j| ≤ U → 0 < eps j → eps j ≤ E →
        let Db := B0.toUV n '' B0.b0D (uIn j)
        let DbClosed := {p : ℝ × ℝ | uIn j ≤ p.1 ∧ p.1 < 0 ∧
          B0.b0VGamma n p.1 ≤ p.2 ∧ p.2 ≤ 0}
        ∃ Ob rb φb : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 3 Lambda DbClosed Ob rb φb ∧
          EqOn Ob (bgCommonLapse hn hLambda (uIn j)) Db ∧
          EqOn rb (bgCommonRadius hn hLambda (uIn j)) Db ∧
          EqOn φb (bgCommonScalar hn hLambda (uIn j)) Db ∧
          ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
            let pb : ℝ × ℝ := (p.1,inverseChart j p.2)
            (∀ q : KFamily,
              |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) p| +
                |partialV DbClosed (q.value DbClosed Ob rb φb) pb| ≤ C * |p.1| ^ (-12 : ℝ) ∧
              |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) p| +
                |partialV DbClosed (q.value DbClosed Ob rb φb) pb| ≤ C * |p.1| ^ (-20 : ℝ) ∧
              |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) p| +
                |partialV DbClosed (q.value DbClosed Ob rb φb) pb| ≤ C * |p.1| ^ (-100 : ℝ)) ∧
            |partialV (De j) (KFamily.value .radialNull (De j) (Omega2e j) (re j) (phie j)) p| +
              |partialV DbClosed (KFamily.value .radialNull DbClosed Ob rb φb) pb| ≤
              C * |p.1| ^ (-8 : ℝ) := by
  obtain ⟨UB,hUB,At,hAt,H⟩ := s2K20_of_source_width hn hLambda
  refine ⟨UB,hUB,At,hAt,?_⟩
  intro J c eps uIn V0 Dsrc Esrc hcn heps hAdmissible huCut hV0 hBgSol hBgCenter hRadiusChart hLapseChart
    De Omega2e re phie V gammaTrace chi Ve inverseChart
    hu hsol hi hDomain hS2C0 hRR654
  obtain ⟨UR,Cr,Cru,Cg,Cn,C1,ER,hUR,hCr,hCru,hCg,hCn,_hC1,hER,hC0⟩ := hS2C0
  obtain ⟨UG,CG,EG,hUG,hCG,hEG,hG⟩ := hRR654
  let Jgood := {j : J // |uIn j| ≤ UG ∧ eps j < EG}
  have hGgood (j : Jgood) := hG j.1 j.2.1 (heps j.1).1 j.2.2 (hAdmissible j.1)
  have hRows := rr65_enlarge_positive (J := Jgood) (n := n)
    (De := fun j => De j.1) (Omega2e := fun j => Omega2e j.1)
    (re := fun j => re j.1) (phie := fun j => phie j.1)
    (uIn := fun j => uIn j.1) (uEnd := fun j => Elem.uEps (eps j.1))
    (Ve := fun j => Ve j.1) (inverseChart := fun j => inverseChart j.1)
    (M := max 1 CG) hCG (le_max_right _ _) (by
      intro j
      obtain ⟨hp, hO, hr, HH⟩ := hGgood j
      refine ⟨hp, hO, hr, ?_⟩
      intro p hp
      obtain ⟨rlo,rhi,glo,ghi,Olo,Ohi,p1,l1,r2,p2,l2,r3,p3,_s1⟩ := HH p hp
      exact ⟨rlo,rhi,glo,ghi,Olo,Ohi,p1,l1,r2,p2,l2,r3,p3⟩)
  obtain ⟨U,C,E,hU,hC,hE,HC⟩ :=
    H Jgood c (fun j => eps j.1) (fun j => uIn j.1) (fun j => V0 j.1)
      (fun j => Dsrc j.1) (fun j => Esrc j.1) hcn
      (fun j => heps j.1) (fun j => huCut j.1) (fun j => hV0 j.1)
      (fun j => hBgSol j.1) (fun j => hBgCenter j.1)
      (fun j => hRadiusChart j.1) (fun j => hLapseChart j.1)
      (fun j => De j.1) (fun j => Omega2e j.1)
      (fun j => re j.1) (fun j => phie j.1) (max 1 CG)
      (le_max_left _ _) (fun j => hu j.1) (fun j => hsol j.1)
      (fun j => hi j.1) (fun j => hDomain j.1)
      (by
        refine ⟨UR,Cr,Cru,Cg,Cn,ER,hUR,hCr,hCru,hCg,hCn,hER,?_⟩
        intro j hj he p hp
        have hc := hC0 j.1 hj he p hp
        exact ⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2.1⟩) hRows
  refine ⟨min U UG,C,min E (EG/2),lt_min hU hUG,hC,lt_min hE (half_pos hEG),?_⟩
  intro j hj he0 he
  exact HC ⟨j,hj.trans (min_le_right _ _),(he.trans (min_le_right _ _)).trans_lt (half_lt_self hEG)⟩
    (hj.trans (min_le_left _ _)) he0 (he.trans (min_le_left _ _))

end CriticalCollapse.MiscBGB
