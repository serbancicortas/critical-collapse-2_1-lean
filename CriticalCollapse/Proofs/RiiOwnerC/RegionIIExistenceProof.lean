module

public import CriticalCollapse.Proofs.RiiOwnerC.OwnerBoundarySource
public import CriticalCollapse.Proofs.RiiOwnerC.OwnerClosedRows
public import CriticalCollapse.Proofs.RiiOwnerC.OwnerSourceRows
public import CriticalCollapse.Proofs.RiiOwnerC.OwnerBoundaryConversion
public import CriticalCollapse.Proofs.RiiOwnerC.OwnerSourceConversion
public import CriticalCollapse.Proofs.RiiOwnerC.OwnerPointwiseConversion

@[expose] public section
namespace CriticalCollapse.RiiOwnerC
open Set Filter Topology Calc B0 Elem B0ChainA RiiOwnerA OwnerTransport
open scoped ContDiff

/-- Graph node P:main-proposition-region-ii (arXiv v1 L.1294--1822, L.1838--1852):
the exact frozen regionIIExistence conclusion, on common source and closed
solution witnesses, with one parameter-only cutoff and coefficient. All source
predecessors and boundary jets are instantiated by proved exports. -/
theorem regionIIExistence_proof (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Set.Ico (-U) 0, ∃ Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ,
      let D := regionI c Λ uIn ∪ regionII c Λ uIn
      let R := regionII c Λ uIn
      let RV := regionIIV n c Λ uIn
      let P := RV ∪ coneC0Minus uIn
      let α := alphaC c
      let κ := kappaLN n c Λ
      let N : ℝ := n
      let γ : ℝ × ℝ → ℝ := fun q => Ω2 q / partialV D r q
      let ξ : ℝ × ℝ → ℝ := fun q => γ q / γ (q.1, vCurve c Λ q.1)
      let lr : ℝ × ℝ → ℝ := fun q => Real.log (partialV D r q)
      let γB : ℝ × ℝ → ℝ := fun q =>
        ((4 : ℝ) ^ (2 * c ^ 2 - 1 / 2) * |q.2| ^ (c ^ 2) * |q.1| ^ (-c ^ 2) +
          |Λ| / (4 * (c ^ 2 + 2)) * |q.1| ^ 2)⁻¹
      let dU := partialU P
      let dV := partialV P
      let γV : ℝ × ℝ → ℝ := fun q => Ω2V q / dV rV q
      let lΩV : ℝ × ℝ → ℝ := fun q => Real.log (Ω2V q)
      let uCV : ℝ → ℝ := fun W => uCurve c Λ (-|W| ^ (2 * n))
      let RI := regionI c Λ uIn
      let θC : ℝ → ℝ := fun v =>
        Real.sqrt (r (uCurve c Λ v, v)) * partialV RI φ (uCurve c Λ v, v) /
          partialV RI r (uCurve c Λ v, v)
      let φC : ℝ → ℝ := fun u => φ (u, vCurve c Λ u)
      let φa := phiA c Λ θC φC
      let w : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, -|q.2| ^ (2 * n))
      let ψ : ℝ × ℝ → ℝ := fun q => φ (w q) - φa (w q)
      let VC : ℝ → ℝ := fun u => coordV n (vCurve c Λ u)
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ D Ω2 r φ) ∧
      HasCenterData D (phiCenterLog c) Ω2 r φ ∧
      HasCurveCData c Λ uIn D C Ω2 r φ ∧
      IsDoubleNullSolution 3 Λ P Ω2V rV φV ∧
      (∀ p ∈ R, rV (p.1, coordV n p.2) = r p ∧ φV (p.1, coordV n p.2) = φ p ∧
        Ω2V (p.1, coordV n p.2) = 2 * N * |coordV n p.2| ^ (2 * N - 1) * Ω2 p) ∧
      (∀ p ∈ RV,
        let E := regionIIRect n c Λ uIn p.1 p.2
        let eU := partialU E ψ
        let eV := partialV E ψ
        -- (A1 II), with delta_1 fixed at L.1654
        (∫ W in VC p.1..p.2, eV (p.1, W) ^ 2) +
            (∫ u' in p.1..uCV p.2, ∫ W in VC u'..p.2, |u'|⁻¹ * eV (u', W) ^ 2) ≤
          |p.1| ^ (2 + (4 * N - 1) / (8 * N ^ 2)) ∧
        -- (A2 II), with delta_2 fixed at L.1677
        (∫ u' in p.1..uCV p.2, |u'| ^ (c ^ 2) * eU (u', p.2) ^ 2) ≤
          |p.1| ^ ((5 * N - 1) / (4 * N ^ 2))) ∧
      (∀ p ∈ R,
        -- (A3 II)
        |γ p - gammaA c Λ p| ≤
          |p.1| ^ ((2 - α) / 2) *
            (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        -- (A4 II)
        |partialV D r p - dvRA c Λ p| ≤
          |p.1| ^ ((2 - α) / 2) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2))) ∧
      (∀ p ∈ R,
        -- `preliminary bounds II`
        C⁻¹ * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ≤ γ p ∧
        γ p ≤ C * (|p.2| ^ (c ^ 2) * |p.1| ^ (-c ^ 2) + |p.1| ^ 2)⁻¹ ∧
        C⁻¹ * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) ≤ partialV D r p ∧
        partialV D r p ≤ C * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)) ∧
        C⁻¹ * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)) ≤ Ω2 p ∧
        Ω2 p ≤ C * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2)) ∧
        -- `preliminary bounds r II`
        |r p - -p.1 / 2| ≤ C * |p.1| ^ (c ^ 2 + 2) ∧
        -- `preliminary bounds du r II`
        |partialU D r p + 1 / 2| ≤ C * |p.1| ^ 2 ∧
        -- `approx formula for gamma in RII`
        |γ p - γB p| ≤ C * (|γB p| * |p.1| ^ (2 - α)) ∧
        |γ p - gammaA c Λ p| ≤ C * (|gammaA c Λ p| * |p.1| ^ (2 - α)) ∧
        -- `du log dv r using xi approx`
        |partialU D lr p - -(|p.1| ^ (1 - α) * ξ p)| ≤
          C * (|(|p.1| ^ (1 - α) * ξ p)| * |p.1| ^ (2 - α)) ∧
        |partialU D lr p - -(|p.1| ^ (1 - α) * ξ p)| ≤ C * |p.1| ^ (1 - α) ∧
        -- `improved A4 II`
        |partialV D r p - dvRA c Λ p| ≤ C * (|dvRA c Λ p| * |p.1| ^ (2 - α)) ∧
        -- L.1645
        |(r p)⁻¹ * partialU D r p - (-p.1 / 2)⁻¹ * (-(1 / 2))| ≤ C * |p.1| ^ (c ^ 2) ∧
        -- L.1648
        |(r p)⁻¹ * partialV D r p - (-p.1 / 2)⁻¹ * dvRA c Λ p| ≤
          C * (|p.1| ^ (1 - α) * (1 + |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2)))) ∧
      (∀ p ∈ RV,
        -- `C0 estimates II`
        C⁻¹ * |p.1| ≤ rV p ∧ rV p ≤ C * |p.1| ∧
        C⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * N - 1) * |p.1| ^ (-c ^ 2))⁻¹ ≤ γV p ∧
        γV p ≤ C * (|p.1| ^ 2 + |p.2| ^ (2 * N - 1) * |p.1| ^ (-c ^ 2))⁻¹ ∧
        C⁻¹ * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * N - 1)) ≤ dV rV p ∧
        dV rV p ≤ C * (|p.1| ^ (c ^ 2 + 2) + |p.2| ^ (2 * N - 1)) ∧
        C⁻¹ * |p.1| ^ (c ^ 2) ≤ Ω2V p ∧ Ω2V p ≤ C * |p.1| ^ (c ^ 2) ∧
        -- `du phi leading asymptotic`
        |dU φV p - (c / |p.1|)| ≤ C * |p.1| ^ (1 - α) ∧
        -- `bound for dV phi II`
        |dV φV p| ≤ C * (|p.2| ^ (N - 1) * |p.1| ^ (-(1 / 2) : ℝ) + |p.1| ^ (c ^ 2 + 1)) ∧
        |dU (dV φV) p| ≤ C * (|p.2| ^ (N - 1) * |p.1| ^ (-(3 / 2) : ℝ) + |p.1| ^ (c ^ 2)) ∧
        -- `bound for du Omega II`
        |dU lΩV p| ≤ C * |p.1| ^ (-1 : ℝ) ∧
        -- `bound for dV Omega II`
        |dV lΩV p| + |dV lΩV (uCV p.2, p.2)| ≤
          C * (|p.1| ^ (c ^ 2 + 1) + |p.2| ^ (N - 1) * |uCV p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV2 r II`
        |dV (dV rV) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 3) +
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 1) * |uCV p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * N - 2)) ∧
        -- L.1732
        |dU (dU rV) p| ≤ C * |p.1| ∧
        -- `bound for dV2 phi II`
        |Real.sqrt (rV p) * dV (dV φV) p| ≤ C * (|p.2| ^ (N - 2) + |p.1| ^ (2 * c ^ 2 + 5 / 2)) ∧
        |dU (dV (dV φV)) p| ≤
          C * (|p.1| ^ (-(3 / 2) : ℝ) * |p.2| ^ (N - 2) + |p.1| ^ (2 * c ^ 2 + 1)) ∧
        -- `bound for dudV Omega II`
        |dU (dV lΩV) p| ≤ C * (|p.1| ^ (c ^ 2) + |p.2| ^ (N - 1) * |p.1| ^ (-(3 / 2) : ℝ)) ∧
        -- `bound for dV2 Omega II`
        |dV (dV lΩV) p| ≤
          C * (|p.1| ^ (2 * c ^ 2 + 2) + |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for 3 der of r II`
        |dU (dU (dV rV)) p| ≤ C * |p.1| ^ (c ^ 2) ∧
        |dU (dV (dV rV)) p| ≤ C * (|p.1| ^ (2 * c ^ 2 + 2) +
          |p.2| ^ (N - 1) * |uCV p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ (c ^ 2 + 1)) ∧
        -- `bound for dV3 r II`
        |dV (dV (dV rV)) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 4) +
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) +
          |p.2| ^ (2 * N - 3)) ∧
        -- `bound for dV3 phi II`
        |Real.sqrt (rV p) * dV (dV (dV φV)) p| ≤
          C * (|p.1| ^ (3 * c ^ 2 + 7 / 2) + |p.2| ^ (N - 3) +
          |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) * |p.1| ^ (c ^ 2 + 3 / 2)) ∧
        -- `bound for dV3 Omega II`
        |dV (dV (dV lΩV)) p| ≤ C * (|p.1| ^ (3 * c ^ 2 + 3) +
          |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ (N - 3) * |p.1| ^ (-(1 / 2) : ℝ)) ∧
        -- `bound for dV4 r II`
        |dV (dV (dV (dV rV))) p| ≤ C * (|p.1| ^ (4 * c ^ 2 + 5) +
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ (N - 3))) ∧
      ContDiffOn ℝ 2 (dU (dV φV)) P ∧ ContDiffOn ℝ 2 (dU (dV lΩV)) P ∧
      ContDiffOn ℝ 3 (dU (dV rV)) P ∧
      ∀ u ∈ Set.Ico uIn 0,
        -- `phi on C0-`
        C⁻¹ * |Real.log (-u)| ≤ |φV (u, 0)| ∧ |φV (u, 0)| ≤ C * |Real.log (-u)| ∧
        C⁻¹ * |u|⁻¹ ≤ |dU φV (u, 0)| ∧ |dU φV (u, 0)| ≤ C * |u|⁻¹ ∧
        |dV φV (u, 0)| ≤ C * |u| ^ (c ^ 2 + 1) ∧
        |dV (dV φV) (u, 0)| ≤ C * |u| ^ (2 * (c ^ 2 + 1)) ∧
        |dV (dV (dV φV)) (u, 0)| ≤ C * |u| ^ (3 * (c ^ 2 + 1)) ∧
        |dU (dV φV) (u, 0)| ≤ C * |u| ^ (c ^ 2 + 1 - 1) ∧
        |dU (dV (dV φV)) (u, 0)| ≤ C * |u| ^ (2 * (c ^ 2 + 1) - 1) ∧
        |dV (dV (dU (dV φV))) (u, 0)| ≤ C * |u| ^ (3 * (c ^ 2 + 1) - 1) ∧
        -- `r on C0-`
        |rV (u, 0) - -u / 2| ≤ C * |u| ^ (c ^ 2 + 2) ∧
        |dU rV (u, 0) + 1 / 2| ≤ C * |u| ^ (c ^ 2 + 1) ∧
        |dV rV (u, 0) - κ / 2 * |u| ^ (c ^ 2 + 2)| ≤
          C * (|κ / 2 * |u| ^ (c ^ 2 + 2)| * |u| ^ (2 - α)) ∧
        -- `der r on C0-`
        |rV (u, 0)| ≤ C * |u| ∧
        |dV rV (u, 0)| ≤ C * |u| ^ (c ^ 2 + 1 + 1) ∧
        |dV (dV rV) (u, 0)| ≤ C * |u| ^ (2 * (c ^ 2 + 1) + 1) ∧
        |dV (dV (dV rV)) (u, 0)| ≤ C * |u| ^ (3 * (c ^ 2 + 1) + 1) ∧
        |dV (dV (dV (dV rV))) (u, 0)| ≤ C * |u| ^ (4 * (c ^ 2 + 1) + 1) ∧
        |dU rV (u, 0)| ≤ C ∧
        |dU (dV rV) (u, 0)| ≤ C * |u| ^ (c ^ 2 + 1) ∧
        |dU (dV (dV rV)) (u, 0)| ≤ C * |u| ^ (2 * (c ^ 2 + 1)) ∧
        |dU (dV (dV (dV rV))) (u, 0)| ≤ C * |u| ^ (3 * (c ^ 2 + 1)) ∧
        |dV (dV (dV (dU (dV rV)))) (u, 0)| ≤ C * |u| ^ (4 * (c ^ 2 + 1)) ∧
        -- `Omega on C0-`
        C⁻¹ * |u| ^ (c ^ 2) ≤ Ω2V (u, 0) ∧ Ω2V (u, 0) ≤ C * |u| ^ (c ^ 2) ∧
        |dU Ω2V (u, 0)| ≤ C * |u| ^ (c ^ 2 - 1) ∧
        |dV lΩV (u, 0)| ≤ C * |u| ^ (c ^ 2 + 1) ∧
        |dV (dV lΩV) (u, 0)| ≤ C * |u| ^ (2 * (c ^ 2 + 1)) ∧
        |dV (dV (dV lΩV)) (u, 0)| ≤ C * |u| ^ (3 * (c ^ 2 + 1)) ∧
        |dU (dV lΩV) (u, 0)| ≤ C * |u| ^ (c ^ 2 + 1 - 1) ∧
        |dU (dV (dV lΩV)) (u, 0)| ≤ C * |u| ^ (2 * (c ^ 2 + 1) - 1) ∧
        |dV (dV (dU (dV lΩV))) (u, 0)| ≤ C * |u| ^ (3 * (c ^ 2 + 1) - 1) ∧
        -- limit of `approx formula for gamma in RII` at `V = 0`
        |Ω2V (u, 0) / dV rV (u, 0) - 4 * (c ^ 2 + 2) * |Λ|⁻¹ * |u| ^ (-2 : ℝ)| ≤
          C * (|4 * (c ^ 2 + 2) * |Λ|⁻¹ * |u| ^ (-2 : ℝ)| * |u| ^ (2 - α)) := by
  have ec : c = b0c n := by
    have hs := b0c_sq_eq n hn
    have hp := b0Par_c_pos n hn
    nlinarith
  subst c
  obtain ⟨UH,hUH,CI,hCI,CH,hCH,HH⟩ := owner_boundary_source n hn Λ hΛ
  obtain ⟨A,hA,UA,hUA,HA⟩ := actualSource_curveData n hn Λ hΛ
  obtain ⟨UB,hUB,HB⟩ := riiBc_global_bootstrap n hn Λ hΛ A hA
  obtain ⟨UF,hUF,CF,hCF,HF⟩ := owner_global_source_rows n hn Λ hΛ A hA
  obtain ⟨UE,hUE,CE,hCE,HE⟩ := owner_closed_source_rows n hn Λ hΛ
  obtain ⟨UG,hUG,CG,hCG,HG⟩ := owner_gamma_boundary n hn Λ hΛ A hA
  obtain ⟨UD,hUD,HD⟩ := riiBc_domain n hn Λ hΛ
  obtain ⟨UP,hUP,_,HP⟩ := b0_source_cutoff n Λ hΛ
  obtain ⟨U,hU,HU⟩ := common_positive_cutoff [UH,UA,UB,UF,UE,UG,UD,UP] (by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
  let C := 1+A+CF+CE+CH+CG
  have hC : 0 < C := by dsimp [C]; linarith only [hA,hCF,hCE,hCH,hCG]
  have hAC : A ≤ C := by dsimp [C]; linarith only [hA,hCF,hCE,hCH,hCG]
  have hFC : CF ≤ C := by dsimp [C]; linarith only [hA,hCF,hCE,hCH,hCG]
  have hEC : CE ≤ C := by dsimp [C]; linarith only [hA,hCF,hCE,hCH,hCG]
  have hHC : CH ≤ C := by dsimp [C]; linarith only [hA,hCF,hCE,hCH,hCG]
  have hGC : CG ≤ C := by dsimp [C]; linarith only [hA,hCF,hCE,hCH,hCG]
  refine ⟨U,hU,C,hC,?_⟩
  intro uIn huIn
  have hu (X : ℝ) (hX : X ∈ [UH,UA,UB,UF,UE,UG,UD,UP]) : uIn ∈ Ico (-X) 0 :=
    ⟨by linarith [huIn.1,HU X hX],huIn.2⟩
  have hcn := b0c_sq_eq n hn
  have hDom := HD (b0c n) hcn uIn (hu UD (by simp))
  have hRI := B0in286.b0RegionI_eq_regionI hn Λ uIn
  have hRII := hyp51_frozen_region hn Λ uIn
  have hRV := (hyp51_frozen_chart hn Λ uIn).1
  have hCone := b0Cone_eq_coneC0Minus uIn
  obtain ⟨Ω0,r0,φ0,Ωs,rs,φs,hAll,hData,hSm,h31,h41,O,r,φ,eO,er,eφ,hClosed,hConeInputs,hBoundary⟩ :=
    HH uIn (hu UH (by simp))
  have hSol := hAll 2 le_rfl
  have hSolI : IsDoubleNullSolution 2 Λ (CriticalCollapse.regionI (b0c n) Λ uIn) Ω0 r0 φ0 := by
    simpa only [hRI] using h31.1 2 le_rfl
  have hDataI : HasCenterData (CriticalCollapse.regionI (b0c n) Λ uIn)
      (phiCenterLog (b0c n)) Ω0 r0 φ0 := by simpa only [hRI] using h31.2.2.2.2.1
  have hCurve := HA (b0c n) hcn uIn (hu UA (by simp)) Ω0 r0 φ0 hSol hData
  have hP1 := HP uIn (show |uIn| ≤ UP by
    rw [abs_of_neg huIn.2]
    linarith [huIn.1,HU UP (by simp)])
  have hcurve : ∀ t ∈ Ico uIn 0, t < vCurve (b0c n) Λ t := by
    intro t ht
    simpa only [hyp51_frozen_curve hn] using glue_curve_gap hΛ huIn.2 hP1 t ht
  have hhalf := HB (b0c n) hcn uIn (hu UB (by simp)) Ω0 r0 φ0
    hSolI hDataI hCurve hSol hData hcurve
  have hRows := HF (b0c n) hcn uIn (hu UF (by simp)) Ω0 r0 φ0
    hSolI hCurve hSol hcurve (fun i p hp => hhalf p hp i)
  have hChart := h41.2.2.1
  have hEq : ∀ p ∈ CriticalCollapse.regionII (b0c n) Λ uIn,
      r (p.1,coordV n p.2) = r0 p ∧ φ (p.1,coordV n p.2) = φ0 p ∧
      O (p.1,coordV n p.2) = 2*(n:ℝ)*|coordV n p.2|^(2*(n:ℝ)-1)*Ω0 p := by
    intro p hp
    have hpB : p ∈ B0.regionII n Λ uIn := hRII ▸ hp
    have hpV : toUV n p ∈ toUV n '' B0.regionII n Λ uIn := mem_image_of_mem _ hpB
    change r (toUV n p) = _ ∧ φ (toUV n p) = _ ∧ O (toUV n p) = _
    rw [er hpV,eφ hpV,eO hpV]
    exact ⟨(hChart p hpB).2.1,(hChart p hpB).2.2,(hChart p hpB).1⟩
  simp only [hRV,hCone] at hClosed hBoundary
  obtain ⟨hrPos,hvPos,hmφ,hmO,hmR,hPoint⟩ :=
    HE (b0c n) hcn uIn (hu UE (by simp)) Ω0 r0 φ0 hSol hData O r φ hClosed hEq
  have hGamma := HG (b0c n) hcn uIn (hu UG (by simp)) Ω0 r0 φ0
    hSol hData hCurve O r φ hClosed hEq hvPos
  have hRID : CriticalCollapse.regionI (b0c n) Λ uIn ⊆ b0D uIn := by
    change CriticalCollapse.regionI (b0c n) Λ uIn ⊆ {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 < 0}
    rw [← hDom]
    exact subset_union_left
  have hCurveDomain : HasCurveCData (b0c n) Λ uIn (b0D uIn) A Ω0 r0 φ0 :=
    Rii283.Xi.hasCurveCData_extension hSol hSolI.2.1 hRID
      (by
        intro p hp
        obtain ⟨hu,he⟩ := Riid288.mem_curveC_iff_vCurve.mp hp
        have ep : p = (p.1,vCurve (b0c n) Λ p.1) := Prod.ext rfl he
        rw [ep]
        exact ⟨hu.1,hu.2,(hcurve p.1 hu).le,le_rfl⟩) hCurve
  refine ⟨Ω0,r0,φ0,O,r,φ,?_⟩
  dsimp only
  rw [hDom]
  obtain ⟨hEnergy,hBoot,hSource⟩ := owner_source_table n hn (b0c n) Λ uIn hCF hFC hRows
  have hPointC := owner_pointwise_table n (b0c n) Λ uIn hCE hEC O r φ hPoint
  have hBoundaryC := owner_boundary_table n hn Λ hΛ hCH hHC hClosed hBoundary
    (fun u hu => (hGamma u hu).trans (mul_le_mul_of_nonneg_right hGC (by positivity)))
  exact ⟨hAll,hData,Rii283.hasCurveCData_mono hAC hCurveDomain,hClosed,hEq,
    hEnergy,hBoot,hSource,hPointC,hmφ,hmO,hmR,hBoundaryC⟩

end CriticalCollapse.RiiOwnerC
