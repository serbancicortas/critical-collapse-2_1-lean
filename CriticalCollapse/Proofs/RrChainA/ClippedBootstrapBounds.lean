module

public import CriticalCollapse.Proofs.RrChainA.ClippedEnergyContinuity
public import CriticalCollapse.Proofs.RrChainA.ClippedGamma
public import CriticalCollapse.Proofs.RrChainA.ClippedPast
public import CriticalCollapse.Proofs.Ria279.SourceCentre

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set DoubleNull GarfExact Ria279 Riabc272 NCData Geom

/-- R63B-3, RR-63B-STEPS L135–143: the normalized, truncated
bootstrap inequalities on a clipped-past set give the physical
energy bound and the full preliminary radius and lapse comparisons. -/
theorem r63b3_clippedPreliminary {D S : Set (ℝ × ℝ)} {Λ c seam δ β : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hcentre : HasCenterData D (phiCenterLog c) Ω r φ)
    (hSD : S ⊆ D) (hS0 : S ⊆ D0)
    (hseam : ∀ p ∈ S, p.1 ≤ seam)
    (hPast : ∀ p ∈ S, clippedDelta7 p.1 p.2 seam ⊆ S)
    (hsmall : ∀ p ∈ S, |p.1|^β ≤ 1/4)
    (hA1 : ∀ p ∈ S, (clippedEnergy7 D (fun q => φ q-phi c q) p.1 p.2 seam/(p.2-p.1)) /
      (max (radiusAverage D r p) (1/8)*|p.1|^δ) ≤ 1)
    (hA2 : ∀ p ∈ S,
      |Real.log (Ω p/max (partialV D r p) (1/8))-Real.log (gamma c p)| / |p.1|^β ≤ 1)
    (hA3 : ∀ p ∈ S, |partialV D r p-1/2| / |p.1|^β ≤ 1) :
    ∀ p ∈ S,
      clippedEnergy7 D (fun q => φ q-phi c q) p.1 p.2 seam ≤ r p*|p.1|^δ ∧
      |Real.log (Ω p/partialV D r p)-Real.log (gamma c p)| ≤ |p.1|^β ∧
      |partialV D r p-1/2| ≤ |p.1|^β ∧
      (1/4 : ℝ) ≤ partialV D r p ∧ partialV D r p ≤ 3/4 ∧
      (p.2-p.1)/4 ≤ r p ∧ r p ≤ 3*(p.2-p.1)/4 ∧
      |r p-(p.2-p.1)/2| ≤ |p.1|^β*(p.2-p.1) ∧
      Ω p = (Ω p/partialV D r p)*partialV D r p ∧
      Real.exp (-1)*gamma c p ≤ Ω p/partialV D r p ∧
      Ω p/partialV D r p ≤ Real.exp 1*gamma c p ∧
      Ω p ≤ 6*(|p.1|/|p.2|)^(c^2) := by
  intro p hp
  have hp0 := hS0 hp
  have hu := hp0.1.trans_lt hp0.2
  have hβ : 0 < |p.1|^β := Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _
  have hδ : 0 < |p.1|^δ := Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _
  have h3p := (div_le_iff₀ hβ).1 (hA3 p hp)
  rw [one_mul] at h3p
  have hdv : 1/4 ≤ partialV D r p := by
    linarith only [(abs_le.mp (h3p.trans (hsmall p hp))).1]
  have hmax : max (partialV D r p) (1/8) = partialV D r p :=
    max_eq_left (by linarith only [hdv])
  have h2p := (div_le_iff₀ hβ).1 (hA2 p hp)
  rw [one_mul,hmax] at h2p
  have hseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ S :=
    hPast p hp ⟨le_rfl,le_min ht.1 (hseam p hp),ht.2⟩
  have h3seg (t : ℝ) (ht : t ∈ Icc p.1 p.2) :
      |partialV D r (p.1,t)-1/2| ≤ |p.1|^β := by
    simpa only [one_mul] using (div_le_iff₀ hβ).1 (hA3 (p.1,t) (hseg t ht))
  have H := r63b3_preliminarySegment hs hcentre
    (by rwa [Prod.mk.eta] : (p.1,p.2) ∈ D0) (hsmall p hp)
    (fun t ht => hSD (hseg t ht)) (by simpa only [Prod.mk.eta] using h2p) h3seg
  simp only [Prod.mk.eta] at H
  have hz : r (p.1,p.1) = 0 :=
    (hcentre.1 _ (hSD (hseg p.1 ⟨le_rfl,hp0.1⟩))).2.mpr rfl
  have h1p : clippedEnergy7 D (fun q => φ q-phi c q) p.1 p.2 seam ≤ r p*|p.1|^δ := by
    by_cases he : p.1 = p.2
    · have hr0 := (hcentre.1 p (hSD hp)).1
      have hE : clippedEnergy7 D (fun q => φ q-phi c q) p.1 p.2 seam = 0 := by
        rw [← he]
        simp [clippedEnergy7,min_eq_left (hseam p hp)]
      rw [hE]
      exact mul_nonneg hr0 hδ.le
    have hp' := lt_of_le_of_ne hp0.1 he
    have hrp : 0 < r p := by linarith only [H.2.2.1,hp']
    have hQ := r63b3_clippedBootstrap_untruncate (Ω := Ω) (f := fun q => φ q-phi c q)
      (seam := seam) (δ := δ) hs.2.1 (hs.2.2.2.1.of_le (by norm_num))
      hp' (fun t ht => hSD (hseg t ht)) hz H.2.2.1 hdv
    have h := hA1 p hp
    rw [hQ.1] at h
    simpa only [one_mul] using (div_le_iff₀ (mul_pos hrp hδ)).1 h
  exact ⟨h1p,h2p,h3p,H⟩

/-- R63B-3, RR-63B-STEPS L161–165: the three bootstrap quantities
vanish on the normalized centre, including the cone vertex. -/
theorem r63b3_clippedBootstrap_center {D : Set (ℝ × ℝ)} {c t seam δ β : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (ht : (t,t) ∈ D) (hts : t ≤ seam) (ht0 : t < 0)
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ) :
    (clippedEnergy7 D (fun q => φ q-phi c q) t t seam/(t-t)) /
      (max (radiusAverage D r (t,t)) (1/8)*|t|^δ) = 0 ∧
    |Real.log (Ω (t,t)/max (partialV D r (t,t)) (1/8))-Real.log (gamma c (t,t))| /
      |t|^β = 0 ∧ |partialV D r (t,t)-1/2| / |t|^β = 0 := by
  have hd := hdata.2 (t,t) ht rfl
  have hγ : gamma c (t,t) = 2 := by
    have hg := garfExact_centre c t ht0
    simp [gamma,hg.2.2.2.2.2.2.1]
  have hmax : max (partialV D r (t,t)) (1/8) = 1/2 := by rw [hd.1]; norm_num
  refine ⟨by simp [clippedEnergy7,min_eq_left hts],?_,?_⟩
  · rw [hmax,hd.2.2.2.2.1,hγ]
    norm_num
  · rw [hd.1,sub_self,abs_zero,zero_div]

end CriticalCollapse.RrChainA
