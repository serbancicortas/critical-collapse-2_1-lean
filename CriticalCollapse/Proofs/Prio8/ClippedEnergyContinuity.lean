module

public import CriticalCollapse.Proofs.Prio8.ClippedAverage
public import CriticalCollapse.Proofs.Riabc272.Bs1

@[expose] public section
namespace CriticalCollapse.Prio8
open Set Filter Topology MeasureTheory CentreExt DoubleNull GarfExact Ri211 Ria279 Riabc272

/-- RR-63B-STEPS L129,L153–157 and F-RIA-2: the source E_Delta/(v-u)
written as affine flux averages, with its zero scalar-error centre value.
The incoming segment stops at min(v,u_epsilon). -/
noncomputable def clippedEnergyAverage (D : Set (ℝ × ℝ))
    (f : ℝ × ℝ → ℝ) (seam : ℝ) (p : ℝ × ℝ) : ℝ :=
  averageV (fun q => (partialV D f q)^2) p +
    (min p.2 seam-p.1)/(p.2-p.1) *
      ∫ σ in (0:ℝ)..1, (partialU D f (p.1+σ*(min p.2 seam-p.1),p.2))^2

/-- Graph node R63B-3, source energy (RR-63B-STEPS L153–157):
the continuous affine representative equals the literal clipped energy
divided by v-u at every point off the centre. -/
theorem r63b3_clippedEnergyAverage_eq {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    {seam : ℝ} {p : ℝ × ℝ} (hp : p.1 < p.2) :
    clippedEnergyAverage D f seam p = clippedEnergy7 D f p.1 p.2 seam/(p.2-p.1) := by
  rw [clippedEnergyAverage,riaBc_averageV_eq hp,
    r63b3_clippedNormalizedIncoming_eq (fun q => (partialU D f q)^2) seam p,← add_div]
  rfl

/-- Graph node R63B-3, centre initialization (RR-63B-STEPS L142–145;
RIA-JET): both frozen first derivatives of the scalar Garfinkle error
vanish on the negative-time centre of a centre-data solution. -/
theorem r63b3_scalarError_centreDerivatives {D : Set (ℝ × ℝ)} {k : ℕ}
    {Λ c : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (hd : HasCenterData D (phiCenterLog c) Ω r φ) (hD0 : D ⊆ D0)
    {t : ℝ} (ht : (t,t) ∈ D) :
    partialU D (fun q => φ q-phi c q) (t,t) = 0 ∧
      partialV D (fun q => φ q-phi c q) (t,t) = 0 := by
  have hc := hd.2 (t,t) ht rfl
  have hG := (GarfProv.explicit_center c).2 (t,t) (hD0 ht) rfl
  have hg2 : ContDiffOn ℝ 2 (phi c) D0 := (garfExact_smooth c).2.of_le (by norm_num)
  have hk : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hs.1
  have hφ := (hs.2.2.2.2.1.of_le hk).differentiableOn (by norm_num) (t,t) ht
  have hg := (hg2.mono hD0).differentiableOn (by norm_num) (t,t) ht
  have eU := Model2.partialU_subset hD0 hs.2.1 ht (hg2.differentiableOn (by norm_num) _ (hD0 ht))
  have eV := Model2.partialV_subset hD0 hs.2.1 ht (hg2.differentiableOn (by norm_num) _ (hD0 ht))
  constructor
  · rw [partialU_sub (hs.2.1 _ ht) hφ hg,eU,hc.2.2.1,hG.2.2.1,sub_self]
  · rw [partialV_sub (hs.2.1 _ ht) hφ hg,eV,hc.2.2.2.1,hG.2.2.2.1,sub_self]

/-- Graph node R63B-3, centre initialization (RR-63B-STEPS L142–145):
the normalized clipped scalar-error energy is zero at every centre point,
including the corner on the clipping seam. -/
theorem r63b3_clippedEnergyAverage_centre {D : Set (ℝ × ℝ)} {k : ℕ}
    {Λ c seam : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (hd : HasCenterData D (phiCenterLog c) Ω r φ) (hD0 : D ⊆ D0)
    {t : ℝ} (ht : (t,t) ∈ D) :
    clippedEnergyAverage D (fun q => φ q-phi c q) seam (t,t) = 0 := by
  have hz := (r63b3_scalarError_centreDerivatives hs hd hD0 ht).2
  simp only [clippedEnergyAverage,sub_self,div_zero,zero_mul,add_zero]
  rw [(riaBc_averages_centre _ t).1,hz]
  norm_num

/-- Graph node R63B-3, continuous normalized energy (RR-63B-STEPS
L153–157; F-RIA-2): E_Delta/(v-u), with its centre value, is continuous
on every clipped-past-closed negative-time part of a classical solution.
All derivatives remain within the original solution domain D. -/
theorem r63b3_clippedEnergyAverage_continuous {D S : Set (ℝ × ℝ)} {k : ℕ}
    {Λ c seam : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution k Λ D Ω r φ)
    (hd : HasCenterData D (phiCenterLog c) Ω r φ)
    (hSD : S ⊆ D) (hD0 : D ⊆ D0)
    (horder : ∀ p ∈ S, p.1 ≤ min p.2 seam)
    (hpast : ∀ p ∈ S, clippedDelta7 p.1 p.2 seam ⊆ S) :
    ContinuousOn (clippedEnergyAverage D (fun q => φ q-phi c q) seam) S := by
  have hk : (2 : WithTop ℕ∞) ≤ k := by exact_mod_cast hs.1
  have hf : ContDiffOn ℝ 2 (fun q => φ q-phi c q) D :=
    (hs.2.2.2.2.1.of_le hk).sub (((garfExact_smooth c).2.of_le (by norm_num)).mono hD0)
  have hV := ((contDiffOn_partialV (n := 1) hf hs.2.1).continuousOn.mono hSD).pow 2
  have hU := ((contDiffOn_partialU (n := 1) hf hs.2.1).continuousOn.mono hSD).pow 2
  exact (r63b3_clippedOutgoingAverage_continuous hV horder hpast).add
    (r63b3_clippedNormalizedIncoming_continuous hU horder hpast (fun t ht => by
      change (partialU D (fun q => φ q-phi c q) (t,t))^2 = 0
      rw [(r63b3_scalarError_centreDerivatives hs hd hD0 (hSD ht)).1]
      norm_num))

end CriticalCollapse.Prio8
