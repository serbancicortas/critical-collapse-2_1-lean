module

public import CriticalCollapse.Proofs.H4Glue.InteriorEndpoint
public import CriticalCollapse.Proofs.H4Glue.RegionIIPredecessor

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.H4Glue
open Set Filter
open scoped Topology ContDiff

/-- Graph node H4-AREA#interior-smooth (H4-CHECK L44–49,271):
the complete Region II predecessor and the landed RII-SM and B0-MONO
exports give all three native smooth fields, positive radial derivative,
and the scaled area datum on the entire exact interval [0,r(u,0-)).
The finite endpoint is identified by the actual coordinate chart. The
centre and its one-sided smoothness are explicit. All clauses of the
unproved parent proposition are retained directly in its named premise;
no exterior or B0-BG predecessor is needed. -/
theorem h4Area_interiorSmooth_from_full_regionII_of_inputs
    (n : ℕ) (hn : 4 ≤ n) (c : ℝ)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n))
    (Λ : ℝ) (hΛ : Λ < 0)
    (hPMainRegionII :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Set.Ico (-U) 0, ∃ Ω2 r φ Ω2V rV φV : ℝ × ℝ → ℝ,
      let D := regionI c Λ uIn ∪ regionII c Λ uIn
      let R := regionII c Λ uIn
      let RV := regionIIV n c Λ uIn
      let P := RV ∪ coneC0Minus uIn
      let α := alphaC c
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
          |p.1| ^ (c ^ 2 + 2) * |p.2| ^ (N - 2) * |uCV p.2| ^ (-(1 / 2) : ℝ) + |p.2| ^ (N - 3))) ) :
    ∃ U > 0, ∀ uin ∈ Ico (-U) 0,
      ∃ Ω r φ ΩV rV φV : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (B0.b0D uin) Ω r φ ∧
        HasCenterData (B0.b0D uin) (phiCenterLog c) Ω r φ ∧
        (ContDiffOn ℝ ∞ Ω (B0.b0D uin) ∧
          ContDiffOn ℝ ∞ r (B0.b0D uin) ∧ ContDiffOn ℝ ∞ φ (B0.b0D uin)) ∧
        (∀ p ∈ B0.b0D uin, 0 < partialV (B0.b0D uin) r p) ∧
        IsDoubleNullSolution 3 Λ (regionIIV n c Λ uin ∪ coneC0Minus uin) ΩV rV φV ∧
        (∀ p ∈ regionII c Λ uin,
          rV (p.1,coordV n p.2) = r p ∧ φV (p.1,coordV n p.2) = φ p) ∧
        ∀ ε : ℝ, 0 < ε → uin ≤ Elem.uEps ε →
          let u := Elem.uEps ε
          let R := fun v => r (u,v)
          let J := Ico u 0
          let f := fun ρ => (1-ε)*φ (u,Function.invFunOn R J ρ)
          Tendsto R (𝓝[<] 0) (𝓝 (rV (u,0))) ∧
          R '' J = Ico 0 (rV (u,0)) ∧
          0 < rV (u,0) ∧
          ContDiffOn ℝ ∞ f (Ico 0 (rV (u,0))) ∧
          ContDiffWithinAt ℝ ∞ f (Ico 0 (rV (u,0))) 0 := by
  obtain ⟨U₀,hU₀,H₀⟩ := RiiOwnerA.riiSm n hn Λ hΛ
  obtain ⟨U₁,hU₁,C,_hC,H₁⟩ := hPMainRegionII
  refine ⟨min U₀ U₁,lt_min hU₀ hU₁,?_⟩
  intro uin huin
  have hu₀ : uin ∈ Ico (-U₀) 0 :=
    ⟨(neg_le_neg (min_le_left U₀ U₁)).trans huin.1,huin.2⟩
  have hu₁ : uin ∈ Ico (-U₁) 0 :=
    ⟨(neg_le_neg (min_le_right U₀ U₁)).trans huin.1,huin.2⟩
  obtain ⟨hD,_⟩ := H₀ c hcn uin hu₀
  obtain ⟨Ω,r,φ,ΩV,rV,φV,hfields⟩ := H₁ uin hu₁
  dsimp only at hfields
  have hnative := hfields.1
  have hdata := hfields.2.1
  have hbar := hfields.2.2.2.1
  have hchart := hfields.2.2.2.2.1
  change B0.b0D uin = regionI c Λ uin ∪ regionII c Λ uin at hD
  rw [← hD] at hnative hdata
  have hs : ContDiffOn ℝ ∞ Ω (B0.b0D uin) ∧
      ContDiffOn ℝ ∞ r (B0.b0D uin) ∧ ContDiffOn ℝ ∞ φ (B0.b0D uin) := by
    refine ⟨?_,?_,?_⟩ <;> apply contDiffOn_infty.mpr <;> intro k
    · exact (hnative (k+2) (by omega)).2.2.1.of_le (by norm_cast; omega)
    · exact (hnative (k+2) (by omega)).2.2.2.1.of_le (by norm_cast; omega)
    · exact (hnative (k+2) (by omega)).2.2.2.2.1.of_le (by norm_cast; omega)
  have hnsol := hnative 2 (by norm_num)
  have hmono := (h4Area_native_smooth (ε := 0) hΛ
    (show uin ∈ Ico uin 0 from ⟨le_rfl,huin.2⟩) hnsol hdata hs).1
  refine ⟨Ω,r,φ,ΩV,rV,φV,hnsol,hdata,hs,?_,hbar,?_,?_⟩
  · intro p hp
    exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hmono p hp).2.1
  · intro p hp
    exact ⟨(hchart p hp).1,(hchart p hp).2.1⟩
  · intro ε hε hcone
    let u := Elem.uEps ε
    have hu : u ∈ Ico uin 0 := ⟨hcone,Elem.uEps_neg hε⟩
    have hlim := h4Area_native_limit_from_regionII hn hΛ hu
      hbar.2.2.2.1.continuousOn (fun p hp => (hchart p hp).1)
    have ha := h4Area_native_smooth (ε := ε) hΛ hu hnsol hdata hs
    have hzero : r (u,u) = 0 := (hdata.1 (u,u) ⟨hu.1,le_rfl,hu.2⟩).2.mpr rfl
    have hmap : MapsTo (fun v => (u,v)) (Ico u 0) (B0.b0D uin) :=
      fun v hv => ⟨hu.1,hv.1,hv.2⟩
    have hR := hs.2.1.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn hmap
    change ContinuousOn (fun v => r (u,v)) (Ico u 0) at hR
    have himage := h4Area_native_image_of_limit hu.2 hR ha.2.1 hzero hlim
    have hpos : 0 < rV (u,0) := by
      have hm : (0:ℝ) ∈ (fun v => r (u,v)) '' Ico u 0 :=
        ⟨u,⟨le_rfl,hu.2⟩,hzero⟩
      rw [himage] at hm
      exact hm.2
    refine ⟨hlim,himage,hpos,?_,?_⟩
    · rw [← himage]
      exact ha.2.2.2.1
    · rw [← himage]
      exact ha.2.2.2.2.2

end CriticalCollapse.H4Glue
