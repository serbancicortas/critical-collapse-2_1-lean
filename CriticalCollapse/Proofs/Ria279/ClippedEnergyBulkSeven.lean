module

public import CriticalCollapse.Proofs.Ria279.ClippedCubicSeven
public import CriticalCollapse.Proofs.Ria279.ClippedInteractionsSeven
public import CriticalCollapse.Proofs.Ria279.ClippedErrorSplitSeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211

/-- R63B-3-SRC-CLIPPED, RR-63B-STEPS L157: the full absolute
energy-error bulk on Delta, before the source flux weight is substituted.
Every geometric comparison, centre singularity and interaction majorant is
derived from the displayed pointwise weights and within-domain equations. -/
theorem r63b3srcClipped_energyBulk7 {G : Set (ℝ × ℝ)} {Λ c C u v seam B : ℝ}
    (huv : u < v) (hv : v < 0) (hseam : u < seam)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hC : 1 ≤ C) (hB : 0 ≤ B)
    (hsmall : C*|u|^2*(|u|/|v|)^(c^2) ≤ 1/64)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ G Ω r φ)
    (hdata : HasCenterData G (phiCenterLog c) Ω r φ) (hD0 : G ⊆ D0)
    (hT : clippedDelta7 u v seam ⊆ G)
    (hp : ∀ p ∈ clippedDelta7 u v seam,
      |partialV G r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ clippedDelta7 u v seam, |partialU G r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ clippedDelta7 u v seam, |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hfa : ∀ t ∈ Icc u v, (∫ s in u..min t seam,
      (partialU G (fun p => φ p-phi c p) (s,t))^2) ≤ B)
    (hfb : ∀ s ∈ Icc u (min v seam), (∫ t in s..v,
      (partialV G (fun p => φ p-phi c p) (s,t))^2) ≤ B) :
    let f := fun q => φ q-phi c q
    (∫ s in u..min v seam, ∫ t in s..v,
      (|riaErrorI G r f (s,t)|+|riaErrorII G r f c (s,t)|)) ≤
      16*C*(r (u,v))^2*(|u|/|v|)^(c^2)*B+
      48*C*r (u,v)*Real.sqrt B*Real.sqrt (r (u,v))*(|u|/|v|)^(c^2-1/2)+
      2*C*Real.sqrt B*((v-u)*Real.sqrt (|u| * Real.log (|u|/|v|))) := by
  intro f
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hI := r63b3srcClipped_cubic7 huv hv hseam hC0 (sq_nonneg c) hB hs hdata hD0 hT
    hp hq hrr hsmall hfa hfb
  have hII := r63b3srcClipped_interactions7 huv hv hseam hc hc1 hC hB hsmall hs hdata hD0 hT
    hp hq hrr hfa hfb
  have hf : ContDiffOn ℝ 2 f G := hs.2.2.2.2.1.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi c) D0).mono hD0)
  have hr2 : ContDiffOn ℝ 2 r G := hs.2.2.2.1.of_le (by norm_num)
  have hz := r63b3srcClipped_centre7 huv hseam hs hdata hD0 hT
  have hpos : ∀ p ∈ clippedDelta7 u v seam, p.1 < p.2 → 0 < r p := by
    intro p hp' hlt
    have hh := hdata.1 p (hT hp')
    exact lt_of_le_of_ne hh.1 (fun he => hlt.ne (hh.2.mp he.symm))
  have hEc := r63b3srcClipped_errorsContinuous7 c hs.2.1 hD0 hr2 hf hT hz hpos
  have hPc := r63b3srcClipped_splitContinuous7 c hs.2.1 hD0 hr2 hf hT hz hpos
  have hm := r63b3srcClipped_bulkMono7 huv.le hseam.le hEc.2.abs
    ((hPc.1.add hPc.2.1).add hPc.2.2)
    (fun p _ => r63b3srcClipped_errorIISplit7 G r f c p)
  simp only [Pi.add_apply] at hm
  have he1 := r63b3srcClipped_bulkAdd7 huv.le hseam.le
    (f := fun p => incomingII G r f c p+outgoingII1 G r f c p)
    (g := outgoingII2 G r f c) (hPc.1.add hPc.2.1) hPc.2.2
  have he2 := r63b3srcClipped_bulkAdd7 huv.le hseam.le hPc.1 hPc.2.1
  rw [he1,he2] at hm
  rw [r63b3srcClipped_bulkAdd7 huv.le hseam.le hEc.1.abs hEc.2.abs]
  exact by nlinarith only [hI,hII.1,hII.2.1,hII.2.2,hm]

end CriticalCollapse.Ria279
