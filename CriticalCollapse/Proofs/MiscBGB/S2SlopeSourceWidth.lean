module

public import CriticalCollapse.Proofs.MiscBGB.LandedComparability
public import CriticalCollapse.Proofs.MiscBGB.S2SlopeContract

public import CriticalCollapse.Proofs.MiscBGB.SecondStripSeamWidth

@[expose] public section
namespace CriticalCollapse.MiscBGB
open Set Gt36 Elem GammaCe Rrx294 RrChainC

/-- Graph node S2-SLOPE-E (BDFAM-CLOSE §§2.2 and 2.6).
The actual fixed-Lambda seam and landed chart comparability supply the
source widths. The complete S2-C0 and RR-65-4 conclusions remain
the two named predecessors. -/
theorem s2SlopeE_of_source_width {n : ℕ} (hn : 4 ≤ n)
    {Lambda : ℝ} (hLambda : Lambda < 0) :
    ∃ UB > 0, ∃ At ≥ (1:ℝ), ∀ (J : Type*) (c : ℝ) (eps uIn V0 : J → ℝ)
      (Dsrc : (j : J) → NonCollapsingInteriorData (uEps (eps j)) (eps j) Lambda)
      (Esrc : (j : J) → NonCollapsingExteriorData (Dsrc j)
        (epsilonSeam c Lambda (eps j)) (epsilonVSeam n c Lambda (eps j)) (V0 j)),
      c^2 = 1-1/(2*(n:ℝ)) →
      (∀ j, 0 < eps j ∧ eps j ≤ 1/16) → (∀ j, uIn j ∈ Ico (-UB) 0) →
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
      ∀ (De : J → Set (ℝ × ℝ)) (Omega2e re phie : J → ℝ × ℝ → ℝ) (A : ℝ),
    let V : J → ℝ := fun j => epsilonVSeam n c Lambda (eps j)
    let gammaTrace : J → ℝ → ℝ := fun j x =>
      (Esrc j).OmegaSq (uEps (eps j),x)/partialV (Esrc j).domain (Esrc j).radius (uEps (eps j),x)
    let chi : J → ℝ → ℝ := fun j => stripOutgoingCoordinate (Elem.uEps (eps j)) c (eps j) (gammaTrace j)
    let Ve : J → ℝ := fun j => chi j (V j)
    let inverseChart : J → ℝ → ℝ := fun j => Function.invFunOn (chi j) (Icc (V j) 0)
    ∀ (hA : 1 ≤ A)
      (hu : ∀ j, uIn j ≤ Elem.uEps (eps j) ∧ Elem.uEps (eps j) < 0)
      (hsol : ∀ j, IsDoubleNullSolution 3 Lambda (De j) (Omega2e j) (re j) (phie j))
      (hi : ∀ j, De j ⊆ closure (interior (De j)))
      (hDomain : ∀ j, Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0 ⊆ De j)
      (hS2C0 : ∃ uR Cr Cru Cg Cn epsR : ℝ,
        0 < uR ∧ 0 < Cr ∧ 0 < Cru ∧ 0 < Cg ∧ 0 < Cn ∧ 0 < epsR ∧ ∀ j,
        |uIn j| ≤ uR → eps j ≤ epsR →
        ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
          Cr⁻¹ * |p.1| ≤ re j p ∧ re j p ≤ Cr * |p.1| ∧
          |partialU (De j) (re j) p| ≤ Cru ∧
          |bondiGammabar (De j) (re j) p| ≤ Cg ∧
          |partialU (De j) (phie j) p| ≤ Cn * |p.1| ^ (-1 : ℝ))
      (hRR654 : ∀ j, ContDiffOn ℝ 3 (phie j) (Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0) ∧
      ContDiffOn ℝ 3 (fun q => Real.log ((Omega2e j) q)) (Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0) ∧
      ContDiffOn ℝ 4 (re j) (Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0) ∧ ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
      A⁻¹ * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ≤ partialV (De j) (re j) p ∧
      partialV (De j) (re j) p ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1)) ∧
      A⁻¹ * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ≤ bondiGamma (De j) (Omega2e j) (re j) p ∧
      bondiGamma (De j) (Omega2e j) (re j) p ≤ A * (|p.1| ^ (1 - 1 / (2 * (n : ℝ))) / (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) + |p.2| ^ (2 * (n : ℝ) - 1))) ∧
      A⁻¹ * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ≤ (Omega2e j) p ∧
      (Omega2e j) p ≤ A * |p.1| ^ (1 - 1 / (2 * (n : ℝ))) ∧
      |partialV (De j) (phie j) p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ (n - 1) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV (De j) (fun q => Real.log ((Omega2e j) q)) p| ≤ A * (|p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1) + |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV (De j) (partialV (De j) (re j)) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 3) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |p.2| ^ ((n : ℝ) - 1 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |p.2| ^ (2 * (n : ℝ) - 2)) ∧
      |partialV (De j) (partialV (De j) (phie j)) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |(inverseChart j) p.2| ^ (n - 2) * |p.1| ^ (-1 / 2 : ℝ)) ∧
      |partialV (De j) (partialV (De j) (fun q => Real.log ((Omega2e j) q))) p| ≤ A * (|p.1| ^ (2 * (1 - 1 / (2 * (n : ℝ))) + 2) + |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2))) ∧
      |partialV (De j) (partialV (De j) (partialV (De j) (re j))) p| ≤ A * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 4) + |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) * |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) + |(inverseChart j) p.2| ^ (2 * (n : ℝ) - 3)) ∧
      |partialV (De j) (partialV (De j) (partialV (De j) (phie j))) p| ≤ A * (|p.1| ^ (3 * (1 - 1 / (2 * (n : ℝ))) + 3) + |(inverseChart j) p.2| ^ (n - 3) * |p.1| ^ (-1 / 2 : ℝ) + |(inverseChart j) p.2| ^ ((n : ℝ) - 2 - (n : ℝ) / ((1 - 1 / (2 * (n : ℝ))) + 2)) * |p.1| ^ ((1 - 1 / (2 * (n : ℝ))) + 1))) ,
      ∃ U C E : ℝ, 0 < U ∧ 0 < C ∧ 0 < E ∧ ∀ j,
        |uIn j| ≤ U → 0 < eps j → eps j ≤ E →
        ∀ p ∈ Icc (uIn j) (Elem.uEps (eps j)) ×ˢ Icc (Ve j) 0,
          (∀ q : KFamily,
            |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) p| ≤ C * |p.1| ^ (-12 : ℝ) ∧
            |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) p| ≤ C * |p.1| ^ (-20 : ℝ) ∧
            |partialV (De j) (q.value (De j) (Omega2e j) (re j) (phie j)) p| ≤ C * |p.1| ^ (-100 : ℝ)) ∧
          |partialV (De j) (KFamily.value .radialNull (De j) (Omega2e j) (re j) (phie j)) p| ≤
            C * |p.1| ^ (-8 : ℝ) := by
  obtain ⟨UB,hUB,At,hAt,HComp⟩ := source_coordinate_comparability n hn Lambda hLambda
  refine ⟨UB,hUB,At,hAt,?_⟩
  intro J c eps uIn V0 Dsrc Esrc hcn heps huCut hV0 hBgSol hBgCenter hRadiusChart hLapseChart
    De Omega2e re phie A V gammaTrace chi Ve inverseChart
    hA hu hsol hi hDomain hS2C0 hRR654
  have hnR : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc : c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) := by
    rw [hcn]
    field_simp
  have hV : ∀ j, V j ≤ 0 := by
    intro j
    exact (RrChainA.rrP_actualVSeamUnit (Dsrc j) (Esrc j) (heps j).1).1.le
  have hcAt : 0 ≤ 4 * At := by positivity
  obtain ⟨KV, hKV1, Hwidth⟩ := secondStrip_source_seam_widths hn hLambda
  have hKV : 0 ≤ KV := zero_le_one.trans hKV1
  have hComp (j : J) (t : ℝ) (ht : t ∈ Icc (V j) 0) :=
    HComp c (eps j) (uIn j) (V0 j) hc (heps j).1
      (show eps j < 1 by linarith only [(heps j).2]) (huCut j)
      (hu j).1 (hV0 j) (Dsrc j) (Esrc j) (hBgSol j) (hBgCenter j)
      (hRadiusChart j) (hLapseChart j) t ht
  have hWidths (j : J) :
      |V j| ≤ KV * |uEps (eps j)| ^ (1 / (n : ℝ)) ∧
      |V j| ^ n ≤ 2 * KV ^ n * |uEps (eps j)| ^ (((1 - 1 / (2 * (n : ℝ))) + 2) / 2) ∧
      |V j| ^ (2 * n) ≤ 4 * KV ^ (2 * n) * |uEps (eps j)| ^ ((1 - 1 / (2 * (n : ℝ))) + 2) ∧
      |Ve j| ≤ (4 * At) * |V j| :=
    let hw := Hwidth c (eps j) hcn (heps j).1 (heps j).2
    ⟨hw.1,hw.2.1,hw.2.2,(hComp j (V j) ⟨le_rfl,hV j⟩).2.2.2.2⟩
  have hTilde : ∀ j t, t ∈ Icc (V j) 0 →
      HasDerivWithinAt (chi j)
        ((2*|uEps (eps j)|^(c^2)/gammaTrace j t)^(eps j*(2-eps j))) (Icc (V j) 0) t ∧
      At⁻¹*(4:ℝ)^(-(c^2+2)) ≤ (2*|uEps (eps j)|^(c^2)/gammaTrace j t)^(eps j*(2-eps j)) ∧
      (2*|uEps (eps j)|^(c^2)/gammaTrace j t)^(eps j*(2-eps j)) ≤ 4*At := by
    intro j t ht
    have hh := hComp j t ht
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
  exact s2SlopeE_of_graph_predecessors (De := De) (Omega2e := Omega2e) (re := re)
    (phie := phie) (uIn := uIn) (V := V) (eps := eps) (gammaTrace := gammaTrace)
    (c := c) (Lambda := Lambda) (KV := KV) (kappa := 4 * At) (A := A) (At := At)
    hn hcn hA hAt hKV hcAt hu hV hsol hi hDomain hTilde hS2C0 hWidths hRR654

end CriticalCollapse.MiscBGB
