module

public import CriticalCollapse.Proofs.Ria279.ClippedCalculusSeven
public import CriticalCollapse.Proofs.Ria279.ClippedCentreSeven
public import CriticalCollapse.Proofs.Ria279.ClippedContinuitySeven
public import CriticalCollapse.Proofs.Ria279.ClippedMonotonicitySeven
public import CriticalCollapse.Proofs.Ria279.ClippedPowerBulkSeven
public import CriticalCollapse.Proofs.Ria279.ClippedLogBulkSeven
public import CriticalCollapse.Proofs.Ria279.ClippedSplitSeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191 Ri211

/-- R63B-3-SRC-CLIPPED, source L1099–1105 and RR-63B-STEPS L157:
the three literal interaction bulk integrals on Delta, from their source
pointwise substitutions and contained outgoing/truncated incoming fluxes. -/
theorem r63b3srcClipped_interactions7 {G : Set (ℝ × ℝ)} {Λ c C u v seam B : ℝ}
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
    (∫ s in u..min v seam, ∫ t in s..v, incomingII G r f c (s,t)) ≤
      32*C*r (u,v)*Real.sqrt B*Real.sqrt (r (u,v))*(|u|/|v|)^(c^2-1/2) ∧
    (∫ s in u..min v seam, ∫ t in s..v, outgoingII1 G r f c (s,t)) ≤
      16*C*r (u,v)*Real.sqrt B*Real.sqrt (r (u,v))*(|u|/|v|)^(c^2-1/2) ∧
    (∫ s in u..min v seam, ∫ t in s..v, outgoingII2 G r f c (s,t)) ≤
      2*C*Real.sqrt B*((v-u)*Real.sqrt (|u| * Real.log (|u|/|v|))) := by
  intro f
  have hC0 : 0 ≤ C := by linarith only [hC]
  have hf : ContDiffOn ℝ 2 f G := hs.2.2.2.2.1.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 2 (phi c) D0).mono hD0)
  have hr2 : ContDiffOn ℝ 2 r G := hs.2.2.2.1.of_le (by norm_num)
  have hz := r63b3srcClipped_centre7 huv hseam hs hdata hD0 hT
  have hpos : ∀ q ∈ clippedDelta7 u v seam, q.1 < q.2 → 0 < r q := by
    intro q hqT hlt
    have hh := hdata.1 q (hT hqT)
    exact lt_of_le_of_ne hh.1 (fun he => hlt.ne (hh.2.mp he.symm))
  have hgeom := r63b3srcClipped_stepZero7 huv.le hv hC0 (sq_nonneg c) hsmall hs hdata hT hp hq hrr
  have hmon := r63b3srcClipped_radiusMonotone7 hseam.le hs.2.1
    (hr2.of_le (by norm_num)) hT
    (fun p hp' => by have hh := (hgeom p hp').2.2.1; linarith)
    (fun p hp' => le_trans (by norm_num) (hgeom p hp').1)
  have hroot : (u,v) ∈ clippedDelta7 u v seam := ⟨le_rfl,le_min huv.le hseam.le,le_rfl⟩
  have hr0 : 0 ≤ r (u,v) := (hdata.1 _ (hT hroot)).1
  have hgap : v-u ≤ 4*r (u,v) := by linarith only [(hgeom _ hroot).2.2.2.2.1]
  have ha : ContinuousOn (partialU G f) (clippedDelta7 u v seam) :=
    (contDiffOn_partialU (n := 1) hf hs.2.1).continuousOn.mono hT
  have hb : ContinuousOn (partialV G f) (clippedDelta7 u v seam) :=
    (contDiffOn_partialV (n := 1) hf hs.2.1).continuousOn.mono hT
  have hcont := r63b3srcClipped_splitContinuous7 c hs.2.1 hD0 hr2 hf hT hz hpos
  have hsplit := r63b3srcClipped_sourceSplit7 huv.le hv hc1 hC hsmall hs hdata hD0 hT hp hq hrr
  let w₁ := fun q : ℝ × ℝ => |q.1|^(c^2-1/2)*|q.2|^(-c^2-1/2)*|partialU G f q|
  let w₂ := fun q : ℝ × ℝ => |q.1|^(c^2-1)*|q.2|^(-c^2)*|partialV G f q|
  let w₃ := fun q : ℝ × ℝ => Real.sqrt (|q.1|/|q.2|)*|partialV G f q|
  have huNe : ∀ q ∈ clippedDelta7 u v seam, |q.1| ≠ 0 := fun q hq =>
    (abs_pos.mpr (((le_min_iff.mp hq.2.1).1.trans hq.2.2).trans_lt hv).ne).ne'
  have hvNe : ∀ q ∈ clippedDelta7 u v seam, |q.2| ≠ 0 := fun q hq =>
    (abs_pos.mpr (hq.2.2.trans_lt hv).ne).ne'
  have hpowU (e : ℝ) : ContinuousOn (fun q : ℝ × ℝ => |q.1|^e) (clippedDelta7 u v seam) :=
    continuous_fst.abs.continuousOn.rpow_const (fun q hq => Or.inl (huNe q hq))
  have hpowV (e : ℝ) : ContinuousOn (fun q : ℝ × ℝ => |q.2|^e) (clippedDelta7 u v seam) :=
    continuous_snd.abs.continuousOn.rpow_const (fun q hq => Or.inl (hvNe q hq))
  have hw₁ : ContinuousOn w₁ (clippedDelta7 u v seam) := ((hpowU _).mul (hpowV _)).mul ha.abs
  have hw₂ : ContinuousOn w₂ (clippedDelta7 u v seam) := ((hpowU _).mul (hpowV _)).mul hb.abs
  have hw₃ : ContinuousOn w₃ (clippedDelta7 u v seam) :=
    (continuous_fst.abs.continuousOn.div continuous_snd.abs.continuousOn hvNe).sqrt.mul hb.abs
  have hmajor : ∀ q ∈ clippedDelta7 u v seam,
      incomingII G r f c q ≤ (4*C*r (u,v))*w₁ q ∧
      outgoingII1 G r f c q ≤ (2*C*r (u,v))*w₂ q ∧
      outgoingII2 G r f c q ≤ (2*C)*w₃ q := by
    intro q hqT
    by_cases he : q.1 = q.2
    · have hqe : q = (q.1,q.1) := Prod.ext rfl he.symm
      have hU0 : partialU G f q = 0 := by
        rw [hqe]; exact (hz q.1 ⟨hqT.1,le_min ((le_min_iff.mp hqT.2.1).1.trans hqT.2.2) (le_min_iff.mp hqT.2.1).2⟩).2.2.2.1
      have hV0 : partialV G f q = 0 := by
        rw [hqe]; exact (hz q.1 ⟨hqT.1,le_min ((le_min_iff.mp hqT.2.1).1.trans hqT.2.2) (le_min_iff.mp hqT.2.1).2⟩).2.2.2.2
      simp [incomingII,outgoingII1,outgoingII2,w₁,w₂,w₃,hU0,hV0]
    · have hh := hsplit q hqT (lt_of_le_of_ne (le_min_iff.mp hqT.2.1).1 he)
      have hm₁ := mul_le_mul_of_nonneg_right (hmon q hqT)
        (show 0 ≤ 4*C*w₁ q by dsimp [w₁]; positivity)
      have hm₂ := mul_le_mul_of_nonneg_right (hmon q hqT)
        (show 0 ≤ 2*C*w₂ q by dsimp [w₂]; positivity)
      dsimp only [w₁,w₂,w₃] at hm₁ hm₂ ⊢
      exact ⟨by nlinarith only [hh.1,hm₁],by nlinarith only [hh.2.1,hm₂],by nlinarith only [hh.2.2]⟩
  have hi₁ := r63b3srcClipped_bulkMono7 huv.le hseam.le hcont.1 (continuousOn_const.mul hw₁)
    (fun q hqT => (hmajor q hqT).1)
  have hi₂ := r63b3srcClipped_bulkMono7 huv.le hseam.le hcont.2.1 (continuousOn_const.mul hw₂)
    (fun q hqT => (hmajor q hqT).2.1)
  have hi₃ := r63b3srcClipped_bulkMono7 huv.le hseam.le hcont.2.2 (continuousOn_const.mul hw₃)
    (fun q hqT => (hmajor q hqT).2.2)
  simp only [Pi.mul_apply] at hi₁ hi₂ hi₃
  simp_rw [intervalIntegral.integral_const_mul] at hi₁ hi₂ hi₃
  have hSch₁ := r63b3srcClipped_incomingBulk7 huv.le hv hseam.le hc hr0 hB hgap ha hfa
  have hSch₂ := r63b3srcClipped_outgoingBulk7 huv.le hv hseam.le hc hr0 hB hgap hb hfb
  have hSch₃ := r63b3srcClipped_logBulk7 huv.le hv hseam.le hB hb hfb
  have hm₁ := mul_le_mul_of_nonneg_left hSch₁ (show 0 ≤ 4*C*r (u,v) by positivity)
  have hm₂ := mul_le_mul_of_nonneg_left hSch₂ (show 0 ≤ 2*C*r (u,v) by positivity)
  have hm₃ := mul_le_mul_of_nonneg_left hSch₃ (show 0 ≤ 2*C by positivity)
  dsimp only [w₁,w₂,w₃] at hi₁ hi₂ hi₃
  exact ⟨by nlinarith only [hi₁,hm₁],by nlinarith only [hi₂,hm₂],by nlinarith only [hi₃,hm₃]⟩

end CriticalCollapse.Ria279
