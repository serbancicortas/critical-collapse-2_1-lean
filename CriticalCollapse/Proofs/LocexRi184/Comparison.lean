module

public import CriticalCollapse.Proofs.LocexRi184.Jets
public import CriticalCollapse.Proofs.GarfProv.Solves

@[expose] public section

namespace CriticalCollapse.LocexRi184

open Set

/-- The Garfinkle centre-data solution of RI-GAPS-A L139–142, on the same closed
centre interval as the comparison solution. The outward tube has width -b/2, so remains
in D₀. This instantiates the landed source carrier and assumes no centre jet. -/
noncomputable def garfinkleCentre (c a b : ℝ) (hab : a < b) (hb : b < 0) : J0c.RegularCentre where
  D := garfinkleDomain
  a := a
  b := b
  h := -b / 2
  Λ := 0
  radius := garfinkleR
  scalar := garfinklePhi c
  lapse := garfinkleOmega2 c
  hab := hab
  hb := hb
  hh := by linarith
  unique := (GarfProv.garfinkleSolves_proof c).1 2 le_rfl |>.2.1
  radiusC2 := ((GarfProv.garfinkleSolves_proof c).1 2 le_rfl).2.2.2.1.of_le (by norm_num)
  scalarC2 := ((GarfProv.garfinkleSolves_proof c).1 2 le_rfl).2.2.2.2.1
  segment := by
    intro s hs t ht
    change s ≤ s + t ∧ s + t < 0
    constructor <;> linarith [hs.2, ht.1, ht.2]
  radiusZero := by intro s _; simp [garfinkleR]
  radiusV := by
    intro s hs
    exact ((GarfProv.garfinkleSolves_proof c).2.2 (s,s) ⟨le_rfl, hs.2.trans_lt hb⟩ rfl).1
  waveScalar := fun p hp => (((GarfProv.garfinkleSolves_proof c).1 2 le_rfl).2.2.2.2.2.2 p hp).1
  waveRadius := fun p hp => (((GarfProv.garfinkleSolves_proof c).1 2 le_rfl).2.2.2.2.2.2 p hp).2.1

/-- Graph node RIA-JET (RI-GAPS-A L139–145): any two centre-data solutions with
the same trace have identical scalar jets through order two and radius jets through
order two, even when their solution domains and cosmological constants differ. -/
theorem riaJet_compareSecond (C G : J0c.RegularCentre)
    (ha : C.a = G.a) (hb : C.b = G.b)
    (htrace : EqOn C.trace G.trace (Icc C.a C.b))
    {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    C.radius (s,s) - G.radius (s,s) = 0 ∧
    partialU C.D C.radius (s,s) - partialU G.D G.radius (s,s) = 0 ∧
    partialV C.D C.radius (s,s) - partialV G.D G.radius (s,s) = 0 ∧
    partialU C.D (partialU C.D C.radius) (s,s) - partialU G.D (partialU G.D G.radius) (s,s) = 0 ∧
    partialU C.D (partialV C.D C.radius) (s,s) - partialU G.D (partialV G.D G.radius) (s,s) = 0 ∧
    partialV C.D (partialV C.D C.radius) (s,s) - partialV G.D (partialV G.D G.radius) (s,s) = 0 ∧
    C.scalar (s,s) - G.scalar (s,s) = 0 ∧
    partialU C.D C.scalar (s,s) - partialU G.D G.scalar (s,s) = 0 ∧
    partialV C.D C.scalar (s,s) - partialV G.D G.scalar (s,s) = 0 ∧
    partialU C.D (partialU C.D C.scalar) (s,s) - partialU G.D (partialU G.D G.scalar) (s,s) = 0 ∧
    partialU C.D (partialV C.D C.scalar) (s,s) - partialU G.D (partialV G.D G.scalar) (s,s) = 0 ∧
    partialV C.D (partialV C.D C.scalar) (s,s) - partialV G.D (partialV G.D G.scalar) (s,s) = 0 := by
  have hsG : s ∈ Icc G.a G.b := by simpa only [← ha, ← hb] using hs
  have hd : EqOn (derivWithin C.trace (Icc C.a C.b))
      (derivWithin G.trace (Icc C.a C.b)) (Icc C.a C.b) :=
    fun t ht => derivWithin_congr htrace (htrace ht)
  have hd₂ := derivWithin_congr hd (hd hs)
  obtain ⟨CrU, CrUV, CrVV, CrUU, CφU, CφV, CφUV, CφVV, CφUU⟩ := J0c.rr63Dc2J0 C hs
  obtain ⟨GrU, GrUV, GrVV, GrUU, GφU, GφV, GφUV, GφVV, GφUU⟩ := J0c.rr63Dc2J0 G hsG
  simp only [← ha, ← hb] at GφU GφV GφUV GφVV GφUU
  rw [C.radiusZero s hs, G.radiusZero s hsG, CrU, GrU, C.radiusV s hs,
    G.radiusV s hsG, CrUU, GrUU, CrUV, GrUV, CrVV, GrVV,
    CφU, GφU, CφV, GφV, CφUU, GφUU, CφUV, GφUV, CφVV, GφVV,
    hd hs, hd₂]
  have ht : C.scalar (s,s) = G.scalar (s,s) := htrace hs
  simp only [ht, sub_self, and_self]

/-- Graph node RIA-JET (RI-GAPS-A L139–145): specialize the complete second-order
difference conclusion to the frozen Garfinkle triple with the same centre datum. -/
theorem riaJet_garfinkleDifferenceSecond (C : J0c.RegularCentre) (c : ℝ)
    (hg : ∀ s ∈ Icc C.a C.b, C.scalar (s,s) = -c * Real.log (-s))
    {s : ℝ} (hs : s ∈ Icc C.a C.b) :
    C.radius (s,s) - garfinkleR (s,s) = 0 ∧
    partialU C.D C.radius (s,s) - partialU garfinkleDomain garfinkleR (s,s) = 0 ∧
    partialV C.D C.radius (s,s) - partialV garfinkleDomain garfinkleR (s,s) = 0 ∧
    partialU C.D (partialU C.D C.radius) (s,s) - partialU garfinkleDomain (partialU garfinkleDomain garfinkleR) (s,s) = 0 ∧
    partialU C.D (partialV C.D C.radius) (s,s) - partialU garfinkleDomain (partialV garfinkleDomain garfinkleR) (s,s) = 0 ∧
    partialV C.D (partialV C.D C.radius) (s,s) - partialV garfinkleDomain (partialV garfinkleDomain garfinkleR) (s,s) = 0 ∧
    C.scalar (s,s) - garfinklePhi c (s,s) = 0 ∧
    partialU C.D C.scalar (s,s) - partialU garfinkleDomain (garfinklePhi c) (s,s) = 0 ∧
    partialV C.D C.scalar (s,s) - partialV garfinkleDomain (garfinklePhi c) (s,s) = 0 ∧
    partialU C.D (partialU C.D C.scalar) (s,s) - partialU garfinkleDomain (partialU garfinkleDomain (garfinklePhi c)) (s,s) = 0 ∧
    partialU C.D (partialV C.D C.scalar) (s,s) - partialU garfinkleDomain (partialV garfinkleDomain (garfinklePhi c)) (s,s) = 0 ∧
    partialV C.D (partialV C.D C.scalar) (s,s) - partialV garfinkleDomain (partialV garfinkleDomain (garfinklePhi c)) (s,s) = 0 := by
  apply riaJet_compareSecond C (garfinkleCentre c C.a C.b C.hab C.hb) rfl rfl ?_ hs
  intro t ht
  change C.scalar (t,t) = garfinklePhi c (t,t)
  rw [hg t ht]
  have he := ((GarfProv.garfinkleSolves_proof c).2.2 (t,t)
    ⟨le_rfl, ht.2.trans_lt C.hb⟩ rfl).2.1
  exact he.symm

end CriticalCollapse.LocexRi184
