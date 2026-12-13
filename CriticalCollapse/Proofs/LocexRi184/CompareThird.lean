module

public import CriticalCollapse.Proofs.LocexRi184.Comparison
public import CriticalCollapse.Proofs.LocexRi184.ThirdScalar
public import CriticalCollapse.Proofs.LocexRi184.Lapse

@[expose] public section

namespace CriticalCollapse.LocexRi184

open Set

/-- Graph node RIA-JET (RI-GAPS-A L139–145): the third scalar jets of two C³
centre-data solutions agree for the same trace, independently of Lambda. -/
theorem riaJet_compareThird (C G : J0c.RegularCentre)
    (ha : C.a = G.a) (hb : C.b = G.b)
    (htrace : EqOn C.trace G.trace (Icc C.a C.b))
    (hrC : ContDiffOn ℝ 3 C.radius C.D) (hφC : ContDiffOn ℝ 3 C.scalar C.D)
    (hrG : ContDiffOn ℝ 3 G.radius G.D) (hφG : ContDiffOn ℝ 3 G.scalar G.D)
    {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    partialU C.D (partialU C.D (partialU C.D C.scalar)) (s,s) -
      partialU G.D (partialU G.D (partialU G.D G.scalar)) (s,s) = 0 ∧
    partialU C.D (partialU C.D (partialV C.D C.scalar)) (s,s) -
      partialU G.D (partialU G.D (partialV G.D G.scalar)) (s,s) = 0 ∧
    partialU C.D (partialV C.D (partialV C.D C.scalar)) (s,s) -
      partialU G.D (partialV G.D (partialV G.D G.scalar)) (s,s) = 0 ∧
    partialV C.D (partialV C.D (partialV C.D C.scalar)) (s,s) -
      partialV G.D (partialV G.D (partialV G.D G.scalar)) (s,s) = 0 := by
  have hsG : s ∈ Icc G.a G.b := by simpa only [← ha, ← hb] using hs
  have hd₁ : EqOn (derivWithin C.trace (Icc C.a C.b))
      (derivWithin G.trace (Icc C.a C.b)) (Icc C.a C.b) :=
    fun t ht => derivWithin_congr htrace (htrace ht)
  have hd₂ : EqOn (derivWithin (derivWithin C.trace (Icc C.a C.b)) (Icc C.a C.b))
      (derivWithin (derivWithin G.trace (Icc C.a C.b)) (Icc C.a C.b)) (Icc C.a C.b) :=
    fun t ht => derivWithin_congr hd₁ (hd₁ ht)
  have hd₃ := derivWithin_congr hd₂ (hd₂ hs)
  obtain ⟨hA, hB, hC, hE⟩ := riaJet_scalarThird C hrC hφC hs
  obtain ⟨gA, gB, gC, gE⟩ := riaJet_scalarThird G hrG hφG hsG
  simp only [← ha, ← hb] at gA gB gC gE
  rw [hA, hB, hC, hE, gA, gB, gC, gE, hd₃]
  simp only [sub_self, and_self]

/-- Graph node RIA-JET (RI-GAPS-A L139–145): all third scalar difference jets
vanish against the frozen Garfinkle triple with the same parameter. -/
theorem riaJet_garfinkleDifferenceThird (C : J0c.RegularCentre) (c : ℝ)
    (hg : ∀ s ∈ Icc C.a C.b, C.scalar (s,s) = -c * Real.log (-s))
    (hr3 : ContDiffOn ℝ 3 C.radius C.D) (hφ3 : ContDiffOn ℝ 3 C.scalar C.D)
    {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    partialU C.D (partialU C.D (partialU C.D C.scalar)) (s,s) -
      partialU garfinkleDomain (partialU garfinkleDomain (partialU garfinkleDomain (garfinklePhi c))) (s,s) = 0 ∧
    partialU C.D (partialU C.D (partialV C.D C.scalar)) (s,s) -
      partialU garfinkleDomain (partialU garfinkleDomain (partialV garfinkleDomain (garfinklePhi c))) (s,s) = 0 ∧
    partialU C.D (partialV C.D (partialV C.D C.scalar)) (s,s) -
      partialU garfinkleDomain (partialV garfinkleDomain (partialV garfinkleDomain (garfinklePhi c))) (s,s) = 0 ∧
    partialV C.D (partialV C.D (partialV C.D C.scalar)) (s,s) -
      partialV garfinkleDomain (partialV garfinkleDomain (partialV garfinkleDomain (garfinklePhi c))) (s,s) = 0 := by
  let G := garfinkleCentre c C.a C.b C.hab C.hb
  apply riaJet_compareThird C G rfl rfl ?_ hr3 hφ3
    (((GarfProv.garfinkleSolves_proof c).1 2 le_rfl).2.2.2.1)
    (((GarfProv.garfinkleSolves_proof c).1 3 (by norm_num)).2.2.2.2.1) hs
  intro t ht
  change C.scalar (t,t) = garfinklePhi c (t,t)
  rw [hg t ht]
  exact (((GarfProv.garfinkleSolves_proof c).2.2 (t,t)
    ⟨le_rfl, ht.2.trans_lt C.hb⟩ rfl).2.1).symm

/-- Graph node RIA-JET (RI-GAPS-A L139–145): the lapse difference and both first
logarithmic lapse differences vanish against the frozen Garfinkle triple. -/
theorem riaJet_garfinkleDifferenceLapse (C : J0c.RegularCentre) (c : ℝ)
    (hQ1 : ContDiffOn ℝ 1 C.lapse C.D)
    (hone : ∀ s ∈ Icc C.a C.b, C.lapse (s,s) = 1)
    (hRay : ∀ p ∈ C.D,
      partialV C.D (fun q => (C.lapse q)⁻¹ * partialV C.D C.radius q) p =
        -((C.lapse p)⁻¹ * C.radius p * partialV C.D C.scalar p ^ 2))
    {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    Real.log (C.lapse (s,s)) - Real.log (garfinkleOmega2 c (s,s)) = 0 ∧
    partialU C.D (fun q => Real.log (C.lapse q)) (s,s) -
      partialU garfinkleDomain (fun q => Real.log (garfinkleOmega2 c q)) (s,s) = 0 ∧
    partialV C.D (fun q => Real.log (C.lapse q)) (s,s) -
      partialV garfinkleDomain (fun q => Real.log (garfinkleOmega2 c q)) (s,s) = 0 := by
  obtain ⟨h0, hu, hv⟩ := riaJet_lapseC1 C hQ1 hone hRay hs
  let G := garfinkleCentre c C.a C.b C.hab C.hb
  have hG1 : ∀ t ∈ Icc G.a G.b, G.lapse (t,t) = 1 := by
    intro t ht
    exact ((GarfProv.garfinkleSolves_proof c).2.2 (t,t)
      ⟨le_rfl, ht.2.trans_lt C.hb⟩ rfl).2.2.2.2.1
  obtain ⟨g0, gu, gv⟩ := riaJet_lapse G ((GarfProv.garfinkleSolves_proof c).1 2 le_rfl) hG1 hs
  change Real.log (garfinkleOmega2 c (s,s)) = 0 at g0
  change partialU garfinkleDomain (fun q => Real.log (garfinkleOmega2 c q)) (s,s) = 0 at gu
  change partialV garfinkleDomain (fun q => Real.log (garfinkleOmega2 c q)) (s,s) = 0 at gv
  rw [h0, hu, hv, g0, gu, gv]
  simp only [sub_self, and_self]

end CriticalCollapse.LocexRi184
