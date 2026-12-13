module

public import CriticalCollapse.Proofs.Ria279.LapseSecondCentre
public import CriticalCollapse.Proofs.Ria279.LapseSecondFormula

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Rij276

/-- Graph node P:main-proposition-region-i#c2-lapse-estimates,
the full centre identity (arXiv v1 L.1238–1240): the second log-lapse
partial equals |Lambda|/2 plus the product of the two scalar partials. -/
theorem ribLapse2_centre_full5 {Λ c K uIn : ℝ} (hΛ : Λ < 0) (hK : 0 < K)
    (huIn : uIn < 0) (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hcentre : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0) :
    let D := regionK (c^2) K uIn
    ∀ t, (t,t) ∈ D → partialV D (partialV D (fun q => Real.log (Ω q))) (t,t) =
      |Λ|/2+partialU D φ (t,t)*partialV D φ (t,t) := by
  intro D
  have hlog : ContDiffOn ℝ 2 (fun q => Real.log (Ω q)) D :=
    hs.2.2.1.log (fun q hq => (hs.2.2.2.2.2.1 q hq).ne')
  have hz (t : ℝ) (ht : (t,t) ∈ D) : partialV D (fun q => Real.log (Ω q)) (t,t) = 0 := by
    rw [GT03.partialV_log (hs.2.1 _ ht) (hs.2.2.1.differentiableOn (by norm_num) _ ht)
      (hs.2.2.2.2.2.1 _ ht).ne',(hcentre t ht).1,(hcentre t ht).2]
    norm_num
  intro t ht
  obtain ⟨b,h,htb,_hb,hh,htube⟩ := regionI_centreTube (sq_nonneg c) hK huIn hP1
    (show t ∈ Ico uIn 0 from ⟨ht.1,ht.2.1⟩)
  have hd (s : ℝ) (hsI : s ∈ Icc t b) : (s,s) ∈ D := by
    simpa using htube s hsI 0 ⟨le_rfl,hh.le⟩
  have hdg : UniqueDiffWithinAt ℝ {s : ℝ | ((s,s) : ℝ × ℝ) ∈ D} t :=
    (uniqueDiffOn_Icc htb t ⟨le_rfl,htb.le⟩).mono hd
  have htan := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal (c := 0)
    (differentiableWithinAt_partialV hlog hs.2.1 ht) hz hdg (hs.2.1 _ ht) ht
  have hw := (hs.2.2.2.2.2.2 (t,t) ht).2.2.1
  rw [abs_of_neg hΛ]
  rw [(hcentre t ht).1] at hw
  linarith only [htan,hw]

/-- Graph node P:main-proposition-region-i#c2-lapse-estimates
(arXiv v1 L.1234–1236): qualitative C3 lapse regularity permits the
source ordering of the third mixed derivative. -/
theorem ribLapse2_commute_third5 {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D)
    {p : ℝ × ℝ} (hp : p ∈ D) (hcl : p ∈ closure (interior D)) :
    partialU D (partialV D (partialV D f)) p = partialV D (partialU D (partialV D f)) p :=
  partialU_partialV_comm (contDiffOn_partialV (n := 2) hf hD) hD hp hcl

/-- Graph node P:main-proposition-region-i#c2-lapse-estimates
(arXiv v1 L.1234–1236): third mixed within-domain derivatives distribute
over the source logarithmic background subtraction. -/
theorem ribLapse2_third_sub5 {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D) (hg : ContDiffOn ℝ 3 g D)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    partialU D (partialV D (partialV D (fun q => f q-g q))) p =
      partialU D (partialV D (partialV D f)) p-partialU D (partialV D (partialV D g)) p := by
  have he : EqOn (partialV D (partialV D (fun q => f q-g q)))
      (fun q => partialV D (partialV D f) q-partialV D (partialV D g) q) D := by
    intro q hq
    exact ribLapse2_second_sub hD (hf.of_le (by norm_num)) (hg.of_le (by norm_num)) hq
  have hfv := contDiffOn_partialV (n := 2) hf hD
  have hgv := contDiffOn_partialV (n := 2) hg hD
  rw [partialU_congr he hp,partialU_sub (hD p hp)
    (differentiableWithinAt_partialV hfv hD hp) (differentiableWithinAt_partialV hgv hD hp)]

end CriticalCollapse.Ria279
