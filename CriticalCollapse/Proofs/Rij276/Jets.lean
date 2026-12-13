module

public import CriticalCollapse.Proofs.Rij276.Geometry
public import CriticalCollapse.Proofs.Riasm275.Regularity
public import CriticalCollapse.Proofs.LocexRi184.RiaRoot

@[expose] public section
namespace CriticalCollapse.Rij276
open Set Ri211 Riabc272 Riasm275 LocexRi184 DoubleNull
open scoped ContDiff

/-- Graph node P:main-proposition-region-i#jets-and-smoothness
(arXiv v1 L.1177–1181): the Region I centre-data solution is smooth on its
closed domain; all mixed difference radius jets through order two and
scalar jets through order three vanish on Gamma. The source solution,
positivity and centre data are precisely the RIA-BC(i) carrier. -/
theorem regionI_jetsAndSmoothness {Λ c K uIn : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K)
    (huIn : uIn < 0) (hcut : |uIn| ≤ bootstrapThreshold Λ (c^2) K)
    {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hpos : ∀ p ∈ regionK (c^2) K uIn, p.1 < p.2 → 0 < r p)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn → r (t,t) = 0 ∧
      partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ φ (t,t) = phiCenterLog c t) :
    ContDiffOn ℝ ∞ Ω (regionK (c^2) K uIn) ∧
    ContDiffOn ℝ ∞ r (regionK (c^2) K uIn) ∧
    ContDiffOn ℝ ∞ φ (regionK (c^2) K uIn) ∧
    (∀ t ∈ Ico uIn 0, ∀ i j : ℕ, i+j ≤ 2 →
      (partialU (regionK (c^2) K uIn))^[i]
        ((partialV (regionK (c^2) K uIn))^[j] (fun q => r q-garfinkleR q)) (t,t) = 0) ∧
    (∀ t ∈ Ico uIn 0, ∀ i j : ℕ, i+j ≤ 3 →
      (partialU (regionK (c^2) K uIn))^[i]
        ((partialV (regionK (c^2) K uIn))^[j] (fun q => φ q-garfinklePhi c q)) (t,t) = 0) := by
  obtain ⟨hΩ,hr,hφ⟩ := riaSm hΛ hc hc1 hK huIn hcut hs hpos hcentre
  have hP1 := riaBc_threshold_p1 hΛ hc hc1 hK huIn hcut
  have hsub : regionK (c^2) K uIn ⊆ garfinkleDomain := by
    intro p hp
    exact ⟨hp.2.2.1,hp.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))⟩
  have hjets (t : ℝ) (ht : t ∈ Ico uIn 0) :
      (∀ i j : ℕ, i+j ≤ 2 →
        (partialU (regionK (c^2) K uIn))^[i]
          ((partialV (regionK (c^2) K uIn))^[j] (fun q => r q-garfinkleR q)) (t,t) = 0) ∧
      (∀ i j : ℕ, i+j ≤ 3 →
        (partialU (regionK (c^2) K uIn))^[i]
          ((partialV (regionK (c^2) K uIn))^[j] (fun q => φ q-garfinklePhi c q)) (t,t) = 0) := by
    obtain ⟨b,h,htb,hb,hh,htube⟩ := regionI_centreTube (sq_nonneg c) hK huIn hP1 ht
    have hd (s : ℝ) (hs' : s ∈ Icc t b) : (s,s) ∈ regionK (c^2) K uIn := by
      simpa using htube s hs' 0 ⟨le_rfl,hh.le⟩
    let C := centreOfSolution hs htb hb hh htube
      (fun s hs' => (hcentre s (hd s hs')).1)
      (fun s hs' => (hcentre s (hd s hs')).2.1)
    have he := riaJet_garfinkleDifferenceWithin C c hsub
      (fun s hs' => (hcentre s (hd s hs')).2.2.2)
      hs.2.2.2.2.2.1
      (fun s hs' => (hcentre s (hd s hs')).2.2.1)
      (fun p hp => (hs.2.2.2.2.2.2 p hp).2.2.2.2)
      (s := t) ⟨le_rfl,htb.le⟩
    refine ⟨he.1,?_⟩
    intro i j hij
    by_cases hlow : i+j ≤ 2
    · exact he.2.1 i j hlow
    · exact he.2.2.1 (hr.of_le (by simp)) (hφ.of_le (by simp)) i j (by omega)
  exact ⟨hΩ,hr,hφ,fun t ht => (hjets t ht).1,fun t ht => (hjets t ht).2⟩

end CriticalCollapse.Rij276
