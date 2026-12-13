module

public import CriticalCollapse.Proofs.Ria279.OwnerPointwiseSeven
public import CriticalCollapse.Proofs.Ria279.OwnerCalculusSeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull GarfExact Ri211 Rij276

/-- Graph node P:main-proposition-region-i (arXiv v1 L.1184–1270):
the complete C0–C3 list in the manuscript's difference-of-derivatives
notation and its displayed minimum weights. A single coefficient may be
enlarged before choosing the initial time and fields. -/
theorem mainPropositionRegionI_canonical7 (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ P > 0, ∃ U > 0, ∀ C : ℝ, P ≤ C → ∀ uIn ∈ Ico (-U) 0,
    let D := regionI c Λ uIn
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ D Ω r φ → HasCenterData D (phiCenterLog c) Ω r φ →
    let f := fun q => φ q-garfinklePhi c q
    let δ := 1+alphaC c/(2*c^2)-alphaC c
    let lΩ := fun q => Real.log (Ω q)
    let lΩG := fun q => Real.log (garfinkleOmega2 c q)
    ∀ p ∈ D,
              |f p| ≤ C * (r p * |p.1| ^ δ) ∧
        |partialU D f p| ≤ C * |p.1| ^ δ ∧
        |partialV D f p| ≤ C * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2) + |p.1| ^ δ) ∧
        |partialV D lΩ p - partialV D lΩG p| ≤
          C * (|p.1| ^ (3 / 2 + (alphaC c) / (2 * c ^ 2) - (alphaC c)) / |p.2| ^ (1 / 2 : ℝ)) ∧
        |partialU D lΩ p - partialU D lΩG p| ≤ C * |p.1| ^ δ ∧
        |partialV D Ω p| ≤ C * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1)) ∧
        |partialU D (partialV D (partialV D r)) p| ≤ C * |p.1 / p.2| ^ (c ^ 2 + 1) ∧
        |partialU D (partialU D (partialV D r)) p| ≤ C * |p.1 / p.2| ^ (c ^ 2) ∧
        |partialV D (partialV D r) p| ≤ C * (r p * |p.1 / p.2| ^ (c ^ 2 + 1)) ∧
        |partialU D (partialU D r) p| ≤ C * |p.1| ∧
        |f p| ≤ C * min (r p ^ 3 * |p.1| ^ (c ^ 2 - 1 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2))
          (r p ^ 2 * |p.1| ^ (c ^ 2 - 1 / 2) * |p.2| ^ (-c ^ 2 + 1 / 2)) ∧
        |partialU D f p| ≤ C * min (r p ^ 2 * |p.1| ^ (c ^ 2 - 1 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2))
          (r p * |p.1| ^ (c ^ 2 - 1 / 2) * |p.2| ^ (-c ^ 2 + 1 / 2)) ∧
        |partialV D f p| ≤ C * (r p ^ 2 * |p.1| ^ (c ^ 2 - 1 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2)) ∧
        |partialU D (partialV D f) p| ≤
          C * (r p * |p.1| ^ (c ^ 2 - 1 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2)) ∧
        |partialV D lΩ p - partialV D lΩG p| ≤
          C * (r p * |p.1| ^ (c ^ 2 + 1 / 2) * |p.2| ^ (-c ^ 2 - 1 / 2)) ∧
        |Ω p - garfinkleOmega2 c p| ≤
          C * (r p * |p.1| ^ (2 * c ^ 2 + 1 / 2) * |p.2| ^ (-2 * c ^ 2 + 1 / 2)) ∧
        |partialV D (partialV D f) p| ≤ C * (r p * |p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1)) ∧
        |partialU D (partialV D (partialV D f)) p| ≤
          C * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1)) ∧
        |partialU D (partialV D (partialV D lΩ)) p - partialU D (partialV D (partialV D lΩG)) p| ≤
          C * (|p.1| ^ (c ^ 2) * |p.2| ^ (-c ^ 2 - 1)) ∧
        |partialV D (partialV D lΩ) p - partialV D (partialV D lΩG) p + Λ / 2| ≤
          C * |p.1 / p.2| ^ (c ^ 2 + 1) ∧
        |partialV D (partialV D Ω) p - partialV D (partialV D (garfinkleOmega2 c)) p| ≤
          C * |p.1 / p.2| ^ (2 * c ^ 2 + 3 / 2) ∧
        |partialV D (partialV D (partialV D r)) p| ≤
          C * (|p.1| ^ (c ^ 2 + 2) * |p.2| ^ (-c ^ 2 - 2)) ∧
        (p.1 < p.2 →
          |partialU D (partialV D (partialV D (partialV D
              (fun q => Real.sqrt (r q) * f q)))) p| ≤
            C * (r p ^ (-(1 / 2) : ℝ) * |p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2))) ∧
        |partialV D (partialV D (partialV D f)) p| ≤
          C * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2)) ∧
        |partialV D (partialV D (partialV D lΩ)) p - partialV D (partialV D (partialV D lΩG)) p| ≤
          C * (|p.1| ^ (c ^ 2 + 1) * |p.2| ^ (-c ^ 2 - 2)) := by
  obtain ⟨P,hP,U,hU,H⟩ := mainPropositionRegionI_pointwise7 c Λ hΛ hc hc1
  refine ⟨P,hP,U,hU,?_⟩
  intro C hPC uIn huIn D Ω r φ hs hdata f δ lΩ lΩG p hp
  have hr : 0 ≤ r p := (hdata.1 p hp).1
  have hd : 0 < c^2 := by linarith only [hc]
  have hK : 0 < (4:ℝ)^zC c*|Λ|^(1/c^2) := mul_pos
    (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have hp0 : p ∈ D0 := by
    apply regionK_subset_D0 hK
    rwa [← regionI_eq_regionK hd]
  have hv : 0 < |p.2| := abs_pos.mpr hp0.2.ne
  obtain ⟨eU,eV,_,_⟩ := mainPropositionRegionI_logError7 hd hΛ hs p hp
  have hδ : δ+1/2 = 3/2+alphaC c/(2*c^2)-alphaC c := by dsimp only [δ]; ring
  have hshift := mainPropositionRegionI_weightShift7 (d := c^2) hv
  obtain ⟨b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,b19,b20,b21,b22,b23,b24⟩ := H uIn huIn Ω r φ hs hdata p hp
  have t0 : |f p| ≤ C*r p*|p.1|^δ := b0.trans (by gcongr)
  have t1 : |partialU D f p| ≤ C*|p.1|^δ := b1.trans (by gcongr)
  have t2 : |partialV D f p| ≤ C*(|p.1|^(c^2+1)*|p.2|^(-(c^2))+|p.1|^δ) := b2.trans (by gcongr)
  have t3 : |partialV D (fun q => Real.log (Ω q)-Real.log (garfinkleOmega2 c q)) p| ≤ C*|p.1|^(δ+1/2)*|p.2|^(-(1:ℝ)/2) := b3.trans (by gcongr)
  have t4 : |partialU D (fun q => Real.log (Ω q)-Real.log (garfinkleOmega2 c q)) p| ≤ C*|p.1|^δ := b4.trans (by gcongr)
  have t5 : |partialV D Ω p| ≤ C*|p.1|^(c^2)*|p.2|^(-(c^2)-1) := b5.trans (by gcongr)
  have t6 : |partialU D (partialV D (partialV D r)) p| ≤ C*(|p.1|/|p.2|)^(c^2+1) := b6.trans (by gcongr)
  have t7 : |partialU D (partialU D (partialV D r)) p| ≤ C*(|p.1|/|p.2|)^(c^2) := b7.trans (by gcongr)
  have t8 : |partialV D (partialV D r) p| ≤ C*r p*(|p.1|/|p.2|)^(c^2+1) := b8.trans (by gcongr)
  have t9 : |partialU D (partialU D r) p| ≤ C*|p.1| := b9.trans (by gcongr)
  have t10 : |f p| ≤ C*min ((r p)^3*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)))
        ((r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2|) := b10.trans (by gcongr)
  have t11 : |partialU D f p| ≤ C*min ((r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)))
        (r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))*|p.2|) := b11.trans (by gcongr)
  have t12 : |partialV D f p| ≤ C*(r p)^2*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) := b12.trans (by gcongr)
  have t13 : |partialU D (partialV D f) p| ≤ C*r p*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) := b13.trans (by gcongr)
  have t14 : |partialV D (fun q => Real.log (Ω q)-Real.log (garfinkleOmega2 c q)) p| ≤ C*r p*(|p.1|^(c^2+1/2)*|p.2|^(-c^2-1/2)) := b14.trans (by gcongr)
  have t15 : |Ω p-garfinkleOmega2 c p| ≤ C*r p*(|p.1|^(2*c^2+1/2)*|p.2|^(-2*c^2+1/2)) := b15.trans (by gcongr)
  have t16 : |partialV D (partialV D f) p| ≤ C*r p*|p.1|^(c^2)*|p.2|^(-c^2-1) := b16.trans (by gcongr)
  have t17 : |partialU D (partialV D (partialV D f)) p| ≤ C*|p.1|^(c^2)*|p.2|^(-c^2-1) := b17.trans (by gcongr)
  have t18 : |partialU D (partialV D (partialV D lΩ)) p-partialU D (partialV D (partialV D lΩG)) p| ≤
        C*|p.1|^(c^2)*|p.2|^(-c^2-1) := b18.trans (by gcongr)
  have t19 : |partialV D (partialV D lΩ) p-partialV D (partialV D lΩG) p+Λ/2| ≤
        C*(|p.1|/|p.2|)^(c^2+1) := b19.trans (by gcongr)
  have t20 : |partialV D (partialV D Ω) p-partialV D (partialV D (garfinkleOmega2 c)) p| ≤
        C*(|p.1|/|p.2|)^(2*c^2+3/2) := b20.trans (by gcongr)
  have t21 : |partialV D (partialV D (partialV D r)) p| ≤
      C*|p.1|^(c^2+2)*|p.2|^(-c^2-2) := b21.trans (by gcongr)
  have t22 : |partialU D (partialV D (partialV D (partialV D
        (fun q => Real.sqrt (r q)*(φ q-garfinklePhi c q))))) p| ≤
        C*(r p)^(-(1:ℝ)/2)*|p.1|^(c^2+1)*|p.2|^(-c^2-2) := b22.trans (by gcongr)
  have t23 : |partialV D (partialV D (partialV D (fun q => φ q-garfinklePhi c q))) p| ≤
        C*|p.1|^(c^2+1)*|p.2|^(-c^2-2) := b23.trans (by gcongr)
  have t24 : |partialV D (partialV D (partialV D lΩ)) p-partialV D (partialV D (partialV D lΩG)) p| ≤
        C*|p.1|^(c^2+1)*|p.2|^(-c^2-2) := b24.trans (by gcongr)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [abs_div,mul_assoc] using t0
  · simpa only [abs_div,mul_assoc] using t1
  · simpa only [abs_div,mul_assoc] using t2
  · rw [← eV]
    rw [hδ] at t3
    have he : |p.2|^(-(1:ℝ)/2) = (|p.2|^((1:ℝ)/2))⁻¹ := by
      rw [show -(1:ℝ)/2 = -((1:ℝ)/2) by ring,Real.rpow_neg hv.le]
    rw [he] at t3
    simpa only [div_eq_mul_inv,mul_assoc] using t3
  · rw [← eU]
    simpa only [mul_assoc] using t4
  · simpa only [abs_div,mul_assoc] using t5
  · simpa only [abs_div,mul_assoc] using t6
  · simpa only [abs_div,mul_assoc] using t7
  · simpa only [abs_div,mul_assoc] using t8
  · simpa only [abs_div,mul_assoc] using t9
  · simpa only [mul_assoc,hshift] using t10
  · simpa only [mul_assoc,hshift] using t11
  · simpa only [abs_div,mul_assoc] using t12
  · simpa only [abs_div,mul_assoc] using t13
  · rw [← eV]
    simpa only [mul_assoc] using t14
  · simpa only [abs_div,mul_assoc] using t15
  · simpa only [abs_div,mul_assoc] using t16
  · simpa only [abs_div,mul_assoc] using t17
  · simpa only [abs_div,mul_assoc] using t18
  · simpa only [abs_div,mul_assoc] using t19
  · simpa only [abs_div,mul_assoc] using t20
  · simpa only [abs_div,mul_assoc] using t21
  · intro _
    simpa only [show -(1:ℝ)/2 = -((1:ℝ)/2) by ring,mul_assoc] using t22
  · simpa only [abs_div,mul_assoc] using t23
  · simpa only [abs_div,mul_assoc] using t24

end CriticalCollapse.Ria279
