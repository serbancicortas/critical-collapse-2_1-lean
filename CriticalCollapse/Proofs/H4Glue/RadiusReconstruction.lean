module

public import CriticalCollapse.Proofs.H4Glue.SourceGeometry
public import CriticalCollapse.Proofs.H4Glue.DomainRadius
public import CriticalCollapse.Proofs.H4Glue.RadiusComparisonRows

@[expose] public section
namespace CriticalCollapse.H4Glue
open Set

/-- Graph node H4-R4II (H4-CHECK L104–106, L285): reconstruct the
uniform fourth-radius estimate from the full Region II predecessor's
lower-order rows and the frozen Raychaudhuri equation. The full parent
conclusion is retained, while its fourth-radius row is unused. All
curve and size bounds are derived before applying the seven-product
estimate; the coefficient precedes the initial cone and the fields. -/
theorem h4R4II_reconstructed_from_full_regionII_of_inputs
    (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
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
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ (regionIIV n c Λ uIn ∪ coneC0Minus uIn) Ω r φ ∧
        ∀ p ∈ regionIIV n c Λ uIn,
          |((partialV (regionIIV n c Λ uIn ∪ coneC0Minus uIn))^[4] r) p| ≤
            C * (|p.1| ^ (4 * c ^ 2 + 5) +
              |p.1| ^ (c ^ 2 + 2) * |p.2| ^ ((n:ℝ) - 2) *
                |uCurve c Λ (-|p.2| ^ (2*n))| ^ (-(1/2):ℝ) +
              |p.2| ^ ((n:ℝ) - 3)) := by
  have hceq : c = Elem.b0c n := by
    have hp := Elem.b0Par_c_pos n hn
    have he := Elem.b0c_sq_eq n hn
    nlinarith only [hc,hp,hcn,he]
  subst c
  obtain ⟨U,hU,C,hC,H⟩ := hPMainRegionII
  obtain ⟨c0,hc0,hpower⟩ := h4Rii_curve_exact_power n hn Λ hΛ
  let K := max (1:ℝ) c0⁻¹
  let B := 2*C+2
  have hK : 1 ≤ K := le_max_left _ _
  have hB : 1 ≤ B := by dsimp only [B]; linarith only [hC]
  have hBp : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let c2 := (2*(n:ℝ)-1)/(2*(n:ℝ))
  have hc2 : Elem.b0c n ^ 2 = c2 := Elem.b0c_sq_eq n hn
  have hnR : (4:ℝ) ≤ n := by exact_mod_cast hn
  let U' := min U (min 1 c0)
  have hU' : 0 < U' := lt_min hU (lt_min zero_lt_one hc0)
  have hUU : U' ≤ U := min_le_left _ _
  have hU1 : U' ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hUc0 : U' ≤ c0 := (min_le_right _ _).trans (min_le_right _ _)
  let F := B^2
  have hF : 1 ≤ F := by dsimp only [F]; nlinarith only [hB]
  refine ⟨U',hU',1000*F^4*K^4,by positivity,?_⟩
  intro uIn huIn
  have huOld : uIn ∈ Ico (-U) 0 := ⟨by linarith only [huIn.1,hUU],huIn.2⟩
  obtain ⟨Ω,r,φ,ΩV,rV,φV,hdata⟩ := H uIn huOld
  dsimp only at hdata
  have hsol := hdata.2.2.2.1
  have hrows := hdata.2.2.2.2.2.2.2.2
  refine ⟨ΩV,rV,φV,hsol,?_⟩
  intro p hp
  obtain ⟨hu,hu0,hVC,hV0⟩ :=
    (SmallB151.regionIIV_iff (by omega : 1 ≤ n) (Elem.b0c n) Λ uIn p).1 hp
  have hVB : p.2 ∈ Ico (B0.b0VC n Λ p.1) 0 := by
    refine ⟨?_,hV0⟩
    simpa only [h4Rii_vCurve_eq_b0vC hn,coordV,B0.b0VC,B0.b0Vchart] using hVC
  have hg := (h4Rii_source_geometry hn hΛ ⟨hu,hu0⟩).2 p.2 hVB
  let W := |uCurve (Elem.b0c n) Λ (-|p.2|^(2*n))|
  have hUp : 0 < |p.1| := abs_pos.mpr hu0.ne
  have hVp : 0 < |p.2| := abs_pos.mpr hV0.ne
  have hWp : 0 < W := abs_pos.mpr hg.2.1.ne
  have hWU : W ≤ |p.1| := by
    dsimp only [W]
    rw [abs_of_neg hg.2.1,abs_of_neg hu0]
    linarith only [hg.1]
  have hUpU : |p.1| ≤ U' := by rw [abs_of_neg hu0]; linarith only [huIn.1,hu]
  have hUp1 : |p.1| ≤ 1 := hUpU.trans hU1
  have hγpos : 0 < 4*(n:ℝ)^2/(6*(n:ℝ)-1) := by
    apply div_pos
    · have : (0:ℝ) < n := by linarith only [hnR]
      positivity
    · linarith only [hnR]
  have hVp1 : |p.2| ≤ 1 := by
    by_contra! hv
    have hpw : 1 < |p.2|^(4*(n:ℝ)^2/(6*(n:ℝ)-1)) :=
      Real.one_lt_rpow hv hγpos
    have hx : c0 < W := by
      rw [show W = c0*|p.2|^(4*(n:ℝ)^2/(6*(n:ℝ)-1)) from hpower p.2]
      nlinarith only [hc0,hpw]
    linarith only [hx,hWU,hUpU,hUc0]
  have hγn : 4*(n:ℝ)^2/(6*(n:ℝ)-1) ≤ n := by
    rw [div_le_iff₀ (by linarith only [hnR] : 0 < 6*(n:ℝ)-1)]
    nlinarith only [hnR]
  have hcurve : |p.2|^(n:ℝ) ≤ K*W := by
    have hexp := Real.rpow_le_rpow_of_exponent_ge hVp hVp1 hγn
    have heq : c0⁻¹*W = |p.2|^(4*(n:ℝ)^2/(6*(n:ℝ)-1)) := by
      dsimp only [W]
      rw [hpower]
      field_simp
    exact hexp.trans (heq.symm.le.trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hWp.le))
  have h := hrows p hp
  rw [hc2] at h
  rcases h with ⟨hrlo,hrhi,hγlo,hγhi,hr1lo,hr1hi,hΩlo,hΩhi,hpu,hp1,hpu1,
    hlu,hl1,hr2,hruu,hp2,hpu2,hluv,hl2,hruuv,hruvv,hr3,hp3,hl3,_⟩
  have hl1' := (le_add_of_nonneg_right (abs_nonneg _)).trans hl1
  have hh := h4R4II_lower_pointwise_calculation hsol (Or.inl hp) hnR rfl
    hUp hVp hWp hUp1 hVp1 hWU hK hcurve hC
    hrlo hrhi hr1lo hr1hi hr2 hr3 hp1 hp2 hp3 hl1' hl2 hl3
  simpa only [hc2,c2,B,F,W,neg_div] using hh

end CriticalCollapse.H4Glue
