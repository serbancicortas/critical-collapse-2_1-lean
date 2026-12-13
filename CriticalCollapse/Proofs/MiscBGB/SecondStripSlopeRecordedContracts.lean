module

public import CriticalCollapse.Proofs.MiscBGB.S2SlopeComplete
public import CriticalCollapse.Proofs.MiscBGB.SecondStripPairComplete

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Gt36 Elem GammaCe Rrx294 RrChainC B0 NCData

/-- Graph node S2-SLOPE-E (BDFAM-CLOSE §2.2): the epsilon half of the source
slopes from the recorded S2-C0 rows and the full RR-65-4 conclusion.
The scalar-u weight used by the radial-null calculation is supplied
by S1 on the intersection of the two admissible ranges. -/
theorem s2SlopeE_of_recorded_predecessors {n : ℕ} (hn : 4 ≤ n)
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
      (hS2C0 : ∃ uR Cr Cru Cg C1 epsR : ℝ,
        0 < uR ∧ 0 < Cr ∧ 0 < Cru ∧ 0 < Cg ∧ 0 < C1 ∧ 0 < epsR ∧ ∀ j,
        |uIn j| ≤ uR → eps j ≤ epsR →
        ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
          Cr⁻¹ * |p.1| ≤ re j p ∧ re j p ≤ Cr * |p.1| ∧
          |partialU (De j) (re j) p| ≤ Cru ∧
          |bondiGammabar (De j) (re j) p| ≤ Cg ∧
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
        ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
          (∀ q : KFamily,
            |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) p| ≤ C * |p.1| ^ (-12 : ℝ) ∧
            |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) p| ≤ C * |p.1| ^ (-20 : ℝ) ∧
            |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) p| ≤ C * |p.1| ^ (-100 : ℝ)) ∧
          |partialV (De j) (KFamily.value .radialNull (De j) (Omega2e j) (re j) (phie j)) p| ≤
            C * |p.1| ^ (-8 : ℝ) := by
  obtain ⟨UB,hUB,At,hAt,H⟩ := s2SlopeE_of_full_source_predecessors hn hLambda
  refine ⟨UB,hUB,At,hAt,?_⟩
  intro J c eps uIn V0 Dsrc Esrc hcn heps hAdmissible huCut hV0 hBgSol hBgCenter hRadiusChart hLapseChart
    De Omega2e re phie V gammaTrace chi Ve inverseChart hu hsol hi hDomain hS2C0 hRR654
  apply H J c eps uIn V0 Dsrc Esrc hcn heps hAdmissible huCut hV0 hBgSol hBgCenter hRadiusChart hLapseChart
    De Omega2e re phie hu hsol hi hDomain ?_ hRR654
  obtain ⟨UR,Cr,Cru,Cg,C1,ER,hUR,hCr,hCru,hCg,hC1,hER,hC0⟩ := hS2C0
  obtain ⟨UG,CG,EG,hUG,hCG,hEG,hG⟩ := hRR654
  refine ⟨min UR UG,Cr,Cru,Cg,CG,C1,min ER (EG/2),lt_min hUR hUG,hCr,hCru,hCg,hCG,hC1,
    lt_min hER (half_pos hEG),?_⟩
  intro j huJ heJ p hp
  obtain ⟨hrlo,hrhi,hru,hgb,hg1⟩ :=
    hC0 j (huJ.trans (min_le_left _ _)) (heJ.trans (min_le_left _ _)) p hp
  have hEJ := (heJ.trans (min_le_right _ _)).trans_lt (half_lt_self hEG)
  obtain ⟨_,_,_,hRows⟩ :=
    hG j (huJ.trans (min_le_right _ _)) (heps j).1 hEJ (hAdmissible j)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hS1⟩ := hRows p hp
  exact ⟨hrlo,hrhi,hru,hgb,hS1,hg1⟩

/-- Graph node S2-K20 (BDFAM-CLOSE §2.6): paired source slopes from
the recorded S2-C0 rows and the full RR-65-4 conclusion.
The scalar-u weight used by the radial-null calculation is supplied
by S1 on the intersection of the two admissible ranges. -/
theorem s2K20_of_recorded_predecessors {n : ℕ} (hn : 4 ≤ n)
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
      (hS2C0 : ∃ uR Cr Cru Cg C1 epsR : ℝ,
        0 < uR ∧ 0 < Cr ∧ 0 < Cru ∧ 0 < Cg ∧ 0 < C1 ∧ 0 < epsR ∧ ∀ j,
        |uIn j| ≤ uR → eps j ≤ epsR →
        ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
          Cr⁻¹ * |p.1| ≤ re j p ∧ re j p ≤ Cr * |p.1| ∧
          |partialU (De j) (re j) p| ≤ Cru ∧
          |bondiGammabar (De j) (re j) p| ≤ Cg ∧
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
  obtain ⟨UB,hUB,At,hAt,H⟩ := s2K20_of_full_source_predecessors hn hLambda
  refine ⟨UB,hUB,At,hAt,?_⟩
  intro J c eps uIn V0 Dsrc Esrc hcn heps hAdmissible huCut hV0 hBgSol hBgCenter hRadiusChart hLapseChart
    De Omega2e re phie V gammaTrace chi Ve inverseChart hu hsol hi hDomain hS2C0 hRR654
  apply H J c eps uIn V0 Dsrc Esrc hcn heps hAdmissible huCut hV0 hBgSol hBgCenter hRadiusChart hLapseChart
    De Omega2e re phie hu hsol hi hDomain ?_ hRR654
  obtain ⟨UR,Cr,Cru,Cg,C1,ER,hUR,hCr,hCru,hCg,hC1,hER,hC0⟩ := hS2C0
  obtain ⟨UG,CG,EG,hUG,hCG,hEG,hG⟩ := hRR654
  refine ⟨min UR UG,Cr,Cru,Cg,CG,C1,min ER (EG/2),lt_min hUR hUG,hCr,hCru,hCg,hCG,hC1,
    lt_min hER (half_pos hEG),?_⟩
  intro j huJ heJ p hp
  obtain ⟨hrlo,hrhi,hru,hgb,hg1⟩ :=
    hC0 j (huJ.trans (min_le_left _ _)) (heJ.trans (min_le_left _ _)) p hp
  have hEJ := (heJ.trans (min_le_right _ _)).trans_lt (half_lt_self hEG)
  obtain ⟨_,_,_,hRows⟩ :=
    hG j (huJ.trans (min_le_right _ _)) (heps j).1 hEJ (hAdmissible j)
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hS1⟩ := hRows p hp
  exact ⟨hrlo,hrhi,hru,hgb,hS1,hg1⟩

end CriticalCollapse.MiscBGB
