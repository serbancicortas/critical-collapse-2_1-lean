module

public import CriticalCollapse.Proofs.Ria279.FifthStep
public import CriticalCollapse.Proofs.Ria279.FifthScalar

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Rij276

/-- Graph node C2PHI-E, E1 (C2PHI-I L186–213): the exact uniform
256*C0^2 fifth-order energy bound, with the genuine finite supremum
constructed and absorbed. The only additional inputs to this intermediate
are the source C3 regularity and the consumed scalar two-jet clauses of
C2PHI-JET. Thus this is not advertised as the complete C2PHI-E root. -/
theorem c2phiE_energy_of_jets {G : Set (ℝ × ℝ)} {Λ c K uIn C : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0) (hC : 1 ≤ C)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hdata : HasCenterData G (phiCenterLog c) Ω r φ)
    (hregion : G ⊆ regionK (c^2) K uIn)
    (hpast : ∀ p ∈ G, centreTriangle p.1 p.2 ⊆ G)
    (hp : ∀ p ∈ G, |partialV G r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ G, |partialU G r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ G, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hφ3 : ContDiffOn ℝ 3 φ G)
    (hjets : ∀ t, (t,t) ∈ G →
      partialU G (fun q => φ q-phi c q) (t,t) = 0 ∧
      partialV G (fun q => φ q-phi c q) (t,t) = 0 ∧
      partialV G (partialU G (fun q => φ q-phi c q)) (t,t) = 0 ∧
      partialV G (partialV G (fun q => φ q-phi c q)) (t,t) = 0) :
    ∀ p ∈ G, energy G (fun q => φ q-phi c q) p ≤
      256*C^2*(r p)^5*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2))^2 := by
  have hD0 : G ⊆ D0 := hregion.trans (regionK_subset_D0 hK)
  let f := fun q => φ q-phi c q
  have hf : ContDiffOn ℝ 3 f G := hφ3.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 3 (phi c) D0).mono hD0)
  have hGeo := riaEs_source_geometry hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr
  have hd : 1/2 ≤ c^2 := by linarith only [hc]
  intro p hpG
  by_cases he : p.1 = p.2
  · simp only [energy,he,intervalIntegral.integral_same,zero_add]
    have hr : 0 ≤ r p := (hdata.1 p hpG).1
    positivity
  · have hlt : p.1 < p.2 := lt_of_le_of_ne (hD0 hpG).1 he
    have hv : p.2 < 0 := (hD0 hpG).2
    have hT := hpast p hpG
    have hz : ∀ t ∈ Icc p.1 p.2,
        partialU G f (t,t) = 0 ∧ partialV G f (t,t) = 0 ∧
        partialV G (partialU G f) (t,t) = 0 ∧ partialV G (partialV G f) (t,t) = 0 :=
      fun t ht => hjets t (hT ⟨ht.1,le_rfl,ht.2⟩)
    have hrad : ∀ q ∈ centreTriangle p.1 p.2, (q.2-q.1)/4 ≤ r q :=
      fun q hqT => (hGeo q (hT hqT)).2.2.2.2.1
    have hcontrol := c2phiE_supremum_control hlt hv hd hs.2.1 hf hT hz hrad
    have hStep : ∀ q ∈ centreTriangle p.1 p.2, q.1 < q.2 →
        energy G f q ≤
          (128*C^2+sSup (improvedEnergyRatios G f r (c^2) p.1 p.2)/2)*improvedWeight (c^2) r q := by
      intro q hqT hqLt
      have hsub : centreTriangle q.1 q.2 ⊆ centreTriangle p.1 p.2 := fun z hz =>
        ⟨hqT.1.trans hz.1,hz.2.1,hz.2.2.trans hqT.2.2⟩
      exact c2phiE_point_step hΛ hcontrol.1 hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr
        hqLt (hT hqT) (fun z hz => hcontrol.2 z (hsub hz))
    have hh := c2phiE_absorb_half_of_step (C := C) hlt hv hd hs.2.1 hf hT hz hrad hStep
    change energy G f p ≤ 256*C^2*improvedWeight (c^2) r p at hh
    dsimp only [improvedWeight] at hh
    dsimp only [f] at hh
    nlinarith only [hh]

/-- Graph node C2PHI-E, E2a (C2PHI-I L219–222): the actual source
solution has the improved cubic radius weight, consuming the source
regularity and the scalar two-jet predecessor clauses. The energy bound
is proved and absorbed here, rather than added as a premise. -/
theorem c2phiE_cubicScalar_of_inputs {G : Set (ℝ × ℝ)} {Λ c K uIn C : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (huIn : uIn < 0) (hC : 1 ≤ C)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hdata : HasCenterData G (phiCenterLog c) Ω r φ)
    (hregion : G ⊆ regionK (c^2) K uIn)
    (hpast : ∀ p ∈ G, centreTriangle p.1 p.2 ⊆ G)
    (hp : ∀ p ∈ G, |partialV G r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ G, |partialU G r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ G, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hφ3 : ContDiffOn ℝ 3 φ G)
    (hjets : ∀ t, (t,t) ∈ G →
      partialU G (fun q => φ q-phi c q) (t,t) = 0 ∧
      partialV G (fun q => φ q-phi c q) (t,t) = 0 ∧
      partialV G (partialU G (fun q => φ q-phi c q)) (t,t) = 0 ∧
      partialV G (partialV G (fun q => φ q-phi c q)) (t,t) = 0) :
    ∀ p ∈ G, |φ p-phi c p| ≤
      32*C*(r p)^3*(|p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)) := by
  have hD0 : G ⊆ D0 := hregion.trans (regionK_subset_D0 hK)
  let f := fun q => φ q-phi c q
  have hf : ContDiffOn ℝ 2 f G := hs.2.2.2.2.1.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi c) D0).mono hD0)
  have hE := c2phiE_energy_of_jets hΛ hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr hφ3 hjets
  have hGeo := riaEs_source_geometry hc hc1 hK huIn hC hsmall hs hdata hregion hpast hp hq hrr
  intro p hpG
  have hT := hpast p hpG
  have hdiag : (p.1,p.1) ∈ G := hT ⟨le_rfl,le_rfl,(hD0 hpG).1⟩
  have hz : f (p.1,p.1) = 0 := by
    have hh := hdata.2 (p.1,p.1) hdiag rfl
    change φ (p.1,p.1)-phi c (p.1,p.1) = 0
    rw [hh.2.1,(garfExact_centre c p.1 ((hD0 hdiag).1.trans_lt (hD0 hdiag).2)).2.2.2.1]
    simp only [phiCenterLog,sub_self]
  exact c2phiE_cubicScalar_of_energy hs.2.1 hf (hD0 hpG).1 (hdata.1 p hpG).1
    (by linarith only [hC]) (by positivity)
    (fun t ht => hT ⟨le_rfl,ht.1,ht.2⟩) hz
    (by linarith only [(hGeo p hpG).2.2.2.2.1]) (hE p hpG)

end CriticalCollapse.Ria279
