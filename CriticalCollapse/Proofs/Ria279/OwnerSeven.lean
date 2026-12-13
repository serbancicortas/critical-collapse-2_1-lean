module

public import CriticalCollapse.Proofs.Ria279.OwnerCanonicalSeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Filter Topology DoubleNull GarfExact Ri211 Riabc272 Rij276 Riasm275

/-- Graph node P:main-proposition-region-i (arXiv v1 L.967–979,L1059–1211):
the full Region I proposition, in the frozen joint statement's order.
One C and one positive cutoff depend only on c and |Lambda|, before the
initial time and all three fields. The smooth solution has the prescribed
centre data, every displayed final bootstrap and C0–C3 bound, and the S1
absolute centre blowup for either sign of c. -/
theorem mainPropositionRegionI (Λ : ℝ) (hΛ : Λ < 0) (c : ℝ) (hc₁ : 3 / 4 ≤ c ^ 2)
    (hc₂ : c ^ 2 < 1) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Set.Ico (-U) 0, ∃ Ω2 r φ : ℝ × ℝ → ℝ,
      let R := regionI c Λ uIn
      let α := alphaC c
      let e₁ := 1 + α / (2 * c ^ 2) - α
      let φt : ℝ × ℝ → ℝ := fun q => φ q - garfinklePhi c q
      let γ : ℝ × ℝ → ℝ := fun q => Ω2 q / partialV R r q
      let γG := garfinkleGamma c
      let lΩ : ℝ × ℝ → ℝ := fun q => Real.log (Ω2 q)
      let lΩG : ℝ × ℝ → ℝ := fun q => Real.log (garfinkleOmega2 c q)
      (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ R Ω2 r φ) ∧
      HasCenterData R (phiCenterLog c) Ω2 r φ ∧
      (∀ p ∈ R,
        -- `prelim est I`
        |γ p - γG p| ≤ C * (|p.1| ^ ((2 - α) / 2) * |γG p|) ∧
        C⁻¹ * |γG p| ≤ |γ p| ∧ |γ p| ≤ C * |γG p| ∧
        |r p - garfinkleR p| ≤ C * (|p.1| ^ ((2 - α) / 2) * |p.2 - p.1|) ∧
        C⁻¹ * (|p.1| - |p.2|) ≤ r p ∧ r p ≤ C * (|p.1| - |p.2|) ∧
        -- `improved bound for dv r I`
        |partialV R r p - partialV R garfinkleR p| ≤ C * (r p ^ 2 * |p.1 / p.2| ^ (c ^ 2)) ∧
        |partialV R r p - partialV R garfinkleR p| ≤ C * |p.1| ^ (2 - α) ∧
        -- `bound for du r I`, `bound for r I`
        |partialU R r p - partialU R garfinkleR p| ≤
          C * min (r p ^ 2 * |p.1 / p.2| ^ (c ^ 2)) (r p * |p.1|) ∧
        |r p - garfinkleR p| ≤ C * min (r p ^ 3 * |p.1 / p.2| ^ (c ^ 2)) (r p ^ 2 * |p.1|) ∧
        -- `energy estimate phi I`
        (∫ v' in p.1..p.2, partialV R φt (p.1, v') ^ 2) +
            (∫ u' in p.1..p.2, partialU R φt (u', p.2) ^ 2) ≤
          C * (r p * |p.1| ^ (2 - α + α * ((1 - c ^ 2) / c ^ 2))) ∧
        -- `estimates for gamma I`
        |Real.log (γ p) - Real.log (γG p)| ≤ C * |p.1| ^ (2 - α) ∧
        C⁻¹ * |p.1 / p.2| ^ (c ^ 2) ≤ Ω2 p ∧ Ω2 p ≤ C * |p.1 / p.2| ^ (c ^ 2) ∧
        C⁻¹ * |p.1 / p.2| ^ (c ^ 2) ≤ γ p ∧ γ p ≤ C * |p.1 / p.2| ^ (c ^ 2) ∧
        -- `C0 phi I`
        |φt p| ≤ C * (r p * |p.1| ^ e₁) ∧
        -- `C1 phi I`
        |partialU R φt p| ≤ C * |p.1| ^ e₁ ∧
        |partialV R φt p| ≤ C * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2) + |p.1| ^ e₁) ∧
        -- `C1 v lapse I`, `C1 u lapse I`
        |partialV R lΩ p - partialV R lΩG p| ≤
          C * (|p.1| ^ (3 / 2 + α / (2 * c ^ 2) - α) / |p.2| ^ (1 / 2 : ℝ)) ∧
        |partialU R lΩ p - partialU R lΩG p| ≤ C * |p.1| ^ e₁ ∧
        -- L.1147
        |partialV R Ω2 p| ≤ C * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1)) ∧
        -- `C1 r I`
        |partialU R (partialV R (partialV R r)) p| ≤ C * |p.1 / p.2| ^ (c ^ 2 + 1) ∧
        |partialU R (partialU R (partialV R r)) p| ≤ C * |p.1 / p.2| ^ (c ^ 2) ∧
        |partialV R (partialV R r) p| ≤ C * (r p * |p.1 / p.2| ^ (c ^ 2 + 1)) ∧
        |partialU R (partialU R r) p| ≤ C * |p.1| ∧
        -- `C0 phi I improved r`, `C1 u phi I improved r`
        |φt p| ≤ C * min (r p ^ 3 * |p.1| ^ (c ^ 2 - 1 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2))
          (r p ^ 2 * |p.1| ^ (c ^ 2 - 1 / 2) * |p.2| ^ (-c ^ 2 + 1 / 2)) ∧
        |partialU R φt p| ≤ C * min (r p ^ 2 * |p.1| ^ (c ^ 2 - 1 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2))
          (r p * |p.1| ^ (c ^ 2 - 1 / 2) * |p.2| ^ (-c ^ 2 + 1 / 2)) ∧
        -- `C1 v phi I improved r`
        |partialV R φt p| ≤ C * (r p ^ 2 * |p.1| ^ (c ^ 2 - 1 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2)) ∧
        |partialU R (partialV R φt) p| ≤
          C * (r p * |p.1| ^ (c ^ 2 - 1 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2)) ∧
        -- `C1 lapse I improved r`
        |partialV R lΩ p - partialV R lΩG p| ≤
          C * (r p * |p.1| ^ (c ^ 2 + 1 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2)) ∧
        |Ω2 p - garfinkleOmega2 c p| ≤
          C * (r p * |p.1| ^ (2 * c ^ 2 + 1 / 2) * |p.2| ^ (-2 * c ^ 2 + 1 / 2)) ∧
        -- `C2 phi I`
        |partialV R (partialV R φt) p| ≤ C * (r p * |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1)) ∧
        |partialU R (partialV R (partialV R φt)) p| ≤
          C * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1)) ∧
        -- `C1 u C2 v lapse I`
        |partialU R (partialV R (partialV R lΩ)) p - partialU R (partialV R (partialV R lΩG)) p| ≤
          C * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1)) ∧
        -- `C2v lapse I`
        |partialV R (partialV R lΩ) p - partialV R (partialV R lΩG) p + Λ / 2| ≤
          C * |p.1 / p.2| ^ (c ^ 2 + 1) ∧
        |partialV R (partialV R Ω2) p - partialV R (partialV R (garfinkleOmega2 c)) p| ≤
          C * |p.1 / p.2| ^ (2 * c ^ 2 + 3 / 2) ∧
        -- `C3 r I`
        |partialV R (partialV R (partialV R r)) p| ≤
          C * (|p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 2)) ∧
        -- `C3 phi I`
        (p.1 < p.2 →
          |partialU R (partialV R (partialV R (partialV R
              (fun q => Real.sqrt (r q) * φt q)))) p| ≤
            C * (r p ^ (-(1 / 2) : ℝ) * |p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2))) ∧
        |partialV R (partialV R (partialV R φt)) p| ≤
          C * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2)) ∧
        -- `C3 lapse I`
        |partialV R (partialV R (partialV R lΩ)) p - partialV R (partialV R (partialV R lΩG)) p| ≤
          C * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2))) ∧
      Tendsto (fun u : ℝ => |φ (u, u)|) (𝓝[<] 0) atTop  := by
  obtain ⟨P,hP,UP,hUP,HP⟩ := mainPropositionRegionI_canonical7 c Λ hΛ hc₁ hc₂
  obtain ⟨E,hE,m,hm,M,hM,U0,hU0,H0⟩ := mainPropositionRegionI_bootstrapClosureI c Λ hΛ hc₁ hc₂
  let K := (4:ℝ)^zC c*|Λ|^(1/c^2)
  let RC := radiusConstant Λ (c^2)
  have hd : 0 < c^2 := by linarith only [hc₁]
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hRC : 0 ≤ RC := (riaBc_constants_positive (Λ := Λ) (d := c^2) hK).1.trans' (by norm_num)
  have hRK : 0 ≤ RC*K^(-c^2) := by positivity
  have hmi : 0 < m⁻¹ := inv_pos.mpr hm
  let C := 4+Real.exp 1+P+E+M+m⁻¹+RC+RC*K^(-c^2)
  have hC : 0 < C := by dsimp only [C]; positivity
  have hC4 : 4 ≤ C := by dsimp only [C]; linarith only [Real.exp_pos 1,hP,hE,hM,hmi,hRC,hRK]
  have hC1 : 1 ≤ C := by linarith only [hC4]
  have hCP : P ≤ C := by dsimp only [C]; linarith only [Real.exp_pos 1,hP,hE,hM,hmi,hRC,hRK]
  have hCE : E ≤ C := by dsimp only [C]; linarith only [Real.exp_pos 1,hP,hE,hM,hmi,hRC,hRK]
  have hCM : M ≤ C := by dsimp only [C]; linarith only [Real.exp_pos 1,hP,hE,hM,hmi,hRC,hRK]
  have hCi : m⁻¹ ≤ C := by dsimp only [C]; linarith only [Real.exp_pos 1,hP,hE,hM,hmi,hRC,hRK]
  have hCR : RC ≤ C := by dsimp only [C]; linarith only [Real.exp_pos 1,hP,hE,hM,hmi,hRC,hRK]
  have hCRK : RC*K^(-c^2) ≤ C := by dsimp only [C]; linarith only [Real.exp_pos 1,hP,hE,hM,hmi,hRC,hRK]
  have hCexp : Real.exp 1 ≤ C := by dsimp only [C]; linarith only [Real.exp_pos 1,hP,hE,hM,hmi,hRC,hRK]
  have him : C⁻¹ ≤ m := (inv_le_comm₀ hC hm).2 hCi
  have hie : C⁻¹ ≤ (Real.exp 1)⁻¹ := (inv_le_inv₀ hC (Real.exp_pos 1)).2 hCexp
  have hi4 : C⁻¹ ≤ (1/4:ℝ) := by simpa using (inv_le_inv₀ hC (by norm_num : (0:ℝ)<4)).2 hC4
  let UB := bootstrapThreshold Λ (c^2) K
  have hUB : 0 < UB := riaBc_threshold_positive hΛ hc₁ hc₂ hK
  let U := min U0 (min UP UB)
  have hU : 0 < U := lt_min hU0 (lt_min hUP hUB)
  refine ⟨U,hU,C,hC,?_⟩
  intro uIn huIn
  have hu0 : uIn ∈ Ico (-U0) 0 := ⟨by have hh := min_le_left U0 (min UP UB); linarith only [huIn.1,hh],huIn.2⟩
  have hup : uIn ∈ Ico (-UP) 0 := ⟨by have hh : U ≤ UP := (min_le_right _ _).trans (min_le_left _ _); linarith only [huIn.1,hh],huIn.2⟩
  have hcut : |uIn| ≤ UB := by
    rw [abs_of_neg huIn.2]
    have hh : U ≤ UB := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [huIn.1,hh]
  obtain ⟨Ω,r,φ,hs,hdata,HB⟩ := H0 uIn hu0
  let D := regionI c Λ uIn
  have HG := mainPropositionRegionI_geometry7 hΛ hc₁ hc₂ huIn.2 hcut hs hdata
  have hP1 := riaBc_threshold_p1 hΛ hc₁ hc₂ hK huIn.2 hcut
  have htrace : ∀ t ∈ Ico uIn 0, φ (t,t) = phiCenterLog c t := by
    intro t ht
    have htd : (t,t) ∈ D := by
      change (t,t) ∈ regionI c Λ uIn
      rw [regionI_eq_regionK hd]
      exact riaSg_diagonal_mem (sq_nonneg c) hK huIn.2 hP1 ht
    exact (hdata.2 (t,t) htd rfl).2.1
  have hsing := (mainPropositionRegionI_singularAtBGamma hc₁ huIn.2 htrace).2.1
  refine ⟨Ω,r,φ,HG.1,hdata,?_,hsing⟩
  intro p hp
  obtain ⟨g0,g1,g2,g3,g4,g5,g6,g7,g8,g9⟩ := HG.2 p hp
  obtain ⟨bE,bG,bgl,bgu,bol,bou⟩ := HB p hp
  have hpoint := HP C hCP uIn hup Ω r φ hs hdata p hp
  have hr : 0 ≤ r p := (hdata.1 p hp).1
  have hp0 : p ∈ D0 := by
    apply regionK_subset_D0 hK
    rwa [← regionI_eq_regionK hd]
  have hdiff : 0 ≤ |p.1|-|p.2| := by
    rw [abs_of_neg hp.2.1,abs_of_neg hp0.2]
    linarith only [hp0.1]
  obtain ⟨_,_,eU,eV⟩ := mainPropositionRegionI_logError7 hd hΛ hs p hp
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hpoint⟩
  · exact g0.trans (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right hC1 (show 0 ≤ |p.1|^((2-alphaC c)/2)*|garfinkleGamma c p| by positivity)))
  · exact (mul_le_mul_of_nonneg_right hie (abs_nonneg _)).trans g1
  · exact g2.trans (mul_le_mul_of_nonneg_right hCexp (abs_nonneg _))
  · exact g3.trans (by
      have hh : (1/2:ℝ) ≤ C := by linarith only [hC4]
      simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right hh (show 0 ≤ |p.1|^((2-alphaC c)/2)*|p.2-p.1| by positivity)))
  · exact (mul_le_mul_of_nonneg_right hi4 hdiff).trans g4
  · exact g5.trans (mul_le_mul_of_nonneg_right (show (3/4:ℝ) ≤ C by linarith only [hC4]) hdiff)
  · rw [eV]
    exact g6.trans (by simpa only [mul_assoc,abs_div] using (mul_le_mul_of_nonneg_right hCR (show 0 ≤ (r p)^2*(|p.1|/|p.2|)^(c^2) by positivity)))
  · rw [eV]
    exact g7.trans (mul_le_mul_of_nonneg_right hCRK (Real.rpow_nonneg (abs_nonneg p.1) _))
  · rw [eU,sub_neg_eq_add]
    simpa only [abs_div] using g8.trans (mul_le_mul_of_nonneg_right hCR (show 0 ≤ min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|) by positivity))
  · simpa only [abs_div] using g9.trans (mul_le_mul_of_nonneg_right hCR (show 0 ≤ min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|) by positivity))
  · have he : 2-alphaC c+alphaC c*(1-c^2)/c^2 = 2-alphaC c+alphaC c*((1-c^2)/c^2) := by ring
    rw [he] at bE
    exact (show _ ≤ E*(r p*|p.1|^(2-alphaC c+alphaC c*((1-c^2)/c^2))) from by
      simpa only [energy,mul_assoc] using bE).trans (by gcongr)
  · exact bG.trans (mul_le_mul_of_nonneg_right hCE (by positivity))
  · simpa only [abs_div] using (mul_le_mul_of_nonneg_right him
      (show 0 ≤ (|p.1|/|p.2|)^(c^2) by positivity)).trans bol
  · simpa only [abs_div] using bou.trans (mul_le_mul_of_nonneg_right hCM (by positivity))
  · simpa only [abs_div] using (mul_le_mul_of_nonneg_right him
      (show 0 ≤ (|p.1|/|p.2|)^(c^2) by positivity)).trans bgl
  · simpa only [abs_div] using bgu.trans (mul_le_mul_of_nonneg_right hCM (by positivity))

end CriticalCollapse.Ria279
