module

public import CriticalCollapse.Proofs.Eps290.InteriorRadius
public import CriticalCollapse.Proofs.Ria279.OwnerGeometrySeven

@[expose] public section
namespace CriticalCollapse.Eps290
open Set GarfExact Ri211 Riabc272 Rij276

/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-interior
(source L2351–2352): the complete Region I quadratic estimate for the
data-level incoming-radius functional. The background estimates are proved
by the landed Region I theorem, not premises. The single constant and
smallness threshold are chosen before the cone and epsilon. -/
theorem futureNonCollapsingProposition_duREpsilonInterior_dataFunctional
    (Lambda : ℝ) (hLambda : Lambda < 0) (c : ℝ) (hc0 : 3 / 4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ U > 0, ∃ C > 0, ∀ uIn ∈ Ico (-U) 0,
      ∀ OmegaSq r phi : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 2 Lambda (regionI c Lambda uIn) OmegaSq r phi →
      HasCenterData (regionI c Lambda uIn) (phiCenterLog c) OmegaSq r phi →
      ∀ eps ∈ Icc (0 : ℝ) 1, ∀ a v : ℝ,
      (a, v) ∈ regionI c Lambda uIn →
      let D := regionI c Lambda uIn
      let gamma := fun t => OmegaSq (a, t) / partialV D r (a, t)
      let radius := fun t => r (a, t)
      let rv := fun t => partialV D r (a, t)
      incomingRadiusTrace a Lambda eps gamma radius rv v =
        -1 / 2 + ∫ t in a..v,
          Lambda / 2 * (2 : ℝ) ^ (eps * (2 - eps)) *
            (gamma t) ^ ((1 - eps)^2) * radius t * rv t ∧
      |incomingRadiusTrace a Lambda eps gamma radius rv v + 1 / 2| ≤ C * |a|^2 := by
  let K := (4 : ℝ)^zC c * |Lambda|^(1/c^2)
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hLambda.ne) _)
  let U := bootstrapThreshold Lambda (c^2) K
  have hU : 0 < U := riaBc_threshold_positive hLambda hc0 hc1 hK
  let C0 := 2 * Real.exp 1 + 1
  have hC0 : 1 ≤ C0 := by
    have := Real.exp_pos (1 : ℝ)
    dsimp [C0]
    linarith
  have hC0pos : 0 < C0 := by linarith
  let C := |Lambda| * C0^2 / (1 - c^2)
  have hC : 0 < C := div_pos (mul_pos (abs_pos.mpr hLambda.ne) (sq_pos_of_pos hC0pos))
    (by linarith)
  refine ⟨U, hU, C, hC, ?_⟩
  intro uIn huIn OmegaSq r phi hs hdata eps heps a v hp
  have hcut : |uIn| ≤ U := by rw [abs_of_neg huIn.2]; linarith [huIn.1]
  let D := regionI c Lambda uIn
  have heD : D = regionK (c^2) K uIn := Ria279.regionI_eq_regionK (by linarith)
  have hD0 : D ⊆ GarfExact.D0 := by
    rw [heD]
    exact regionK_subset_D0 hK
  have hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p := by
    intro p hp hlt
    have hpD : p ∈ D := by rwa [heD]
    have hd := hdata.1 p hpD
    exact lt_of_le_of_ne hd.1 (fun he => hlt.ne (hd.2.mp he.symm))
  have hcentre : ∀ t, (t, t) ∈ regionK (c^2) K uIn → r (t, t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t, t) = 1/2 ∧ OmegaSq (t, t) = 1 ∧
      phi (t, t) = phiCenterLog c t := by
    intro t ht
    have htD : (t,t) ∈ D := by rwa [heD]
    have hh := hdata.2 (t,t) htD rfl
    refine ⟨(hdata.1 (t,t) htD).2.mpr rfl, ?_, hh.2.2.2.2.1, hh.2.1⟩
    rw [← heD]
    exact hh.1
  have hsK : IsDoubleNullSolution 2 Lambda (regionK (c^2) K uIn) OmegaSq r phi := by
    rw [← heD]
    exact hs
  have hRad := riaBc_global_radius_errors hLambda hc0 hc1 hK huIn.2 hcut
    hsK hpos hcentre
  have hComp := riaBc_global_comparisons hLambda hc0 hc1 hK huIn.2 hcut
    hsK hpos hcentre
  have ha : a < 0 := hp.2.1
  have hv : v < 0 := (hD0 hp).2
  have hav : a ≤ v := (hD0 hp).1
  have hseg : ∀ t ∈ Icc a v, (a,t) ∈ D := by
    intro t ht
    exact ⟨hp.1, hp.2.1, ht.1, ht.2.trans hp.2.2.2⟩
  have hprelim : ∀ t ∈ Icc a v,
      0 ≤ OmegaSq (a,t) / partialV D r (a,t) ∧
      OmegaSq (a,t) / partialV D r (a,t) ≤ C0 * |a/t|^(c^2) ∧ |r (a,t)| ≤ C0 * |a| := by
    intro t ht
    have htD := hseg t ht
    have htK : (a,t) ∈ regionK (c^2) K uIn := by rwa [← heD]
    have hR := hRad (a,t) htK
    have hG := hComp (a,t) htK
    rw [← heD] at hR hG
    have hrv : 0 < partialV D r (a,t) := by linarith [hR.1]
    have hr0 : 0 ≤ r (a,t) := (hdata.1 (a,t) htD).1
    have ht0 : t < 0 := ht.2.trans_lt hv
    refine ⟨(div_pos (hs.2.2.2.2.2.1 (a,t) htD) hrv).le, ?_, ?_⟩
    · have he : 2 * Real.exp (1/2 : ℝ) ≤ C0 := by
        have hh : Real.exp (1/2 : ℝ) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
        dsimp [C0]
        linarith
      calc
        _ ≤ 2 * Real.exp (1/2 : ℝ) * (|a|/|t|)^(c^2) := hG.2.2.1
        _ ≤ C0 * |a/t|^(c^2) := by rw [abs_div]; gcongr
    · rw [abs_of_nonneg hr0]
      have hrupper := hR.2.2.2.2.2.1
      have htD0 := hD0 htD
      rw [abs_of_neg ha]
      have hC0a : -a ≤ C0 * -a := by nlinarith
      linarith [htD0.2]
  have hdvr : ∀ t ∈ Icc a v, |partialV D r (a,t)| ≤ 1 := by
    intro t ht
    have htK : (a,t) ∈ regionK (c^2) K uIn := by rw [← heD]; exact hseg t ht
    have hR := hRad (a,t) htK
    rw [← heD] at hR
    rw [abs_of_nonneg (by linarith [hR.1] : 0 ≤ partialV D r (a,t))]
    linarith [hR.2.1]
  exact futureNonCollapsingProposition_duREpsilonInterior_of_regionIBounds ha hav hv
    (sq_nonneg c) hc1 hC0 heps.1 heps.2 _ _ _ hprelim hdvr

end CriticalCollapse.Eps290
