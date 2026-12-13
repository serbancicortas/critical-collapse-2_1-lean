module

public import CriticalCollapse.Proofs.Ria279.C2Source
public import CriticalCollapse.Proofs.Rij276.WaveDifference

@[expose] public section
namespace CriticalCollapse.Ria279
open Set DoubleNull CentreExt GarfExact LocRi191 Ri211 Rij276

/-- Graph node C2PHI-MAIN, E5/E6 regularity (C2PHI-I L299–338):
the source forcing extends as a C1 function to Gamma, because its
actual wave-equation expression contains no radius quotient. This
proves the extension and never assumes global differentiability. -/
theorem c2phiMain_forcingRegularity_source {Λ c K C uIn : ℝ}
    (hΛ : Λ < 0) (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) (hK : 0 < K) (hC : 1 ≤ C) (huIn : uIn < 0)
    (hsmall : C*epsilonK (c^2) K uIn ≤ 1/64)
    (hP1 : K*|uIn|^(c^2+1) < 1)
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω r φ)
    (hΓ : ∀ t, (t,t) ∈ regionK (c^2) K uIn →
      r (t,t) = 0 ∧ partialV (regionK (c^2) K uIn) r (t,t) = 1/2 ∧
      Ω (t,t) = 1 ∧ partialV (regionK (c^2) K uIn) Ω (t,t) = 0 ∧
      φ (t,t) = phiCenterLog c t)
    (hp : ∀ p ∈ (regionK (c^2) K uIn), |partialV (regionK (c^2) K uIn) r p-1/2| ≤ C*(r p)^2*(|p.1|/|p.2|)^(c^2))
    (hq : ∀ p ∈ (regionK (c^2) K uIn), |partialU (regionK (c^2) K uIn) r p+1/2| ≤
      C*min ((r p)^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|))
    (hrr : ∀ p ∈ (regionK (c^2) K uIn), |r p-radius p| ≤
      C*min ((r p)^3*(|p.1|/|p.2|)^(c^2)) ((r p)^2*|p.1|))
    (hφ3 : ContDiffOn ℝ 3 φ (regionK (c^2) K uIn))
    (hΩ : ∀ p ∈ (regionK (c^2) K uIn), Ω p ≤ C*(|p.1|/|p.2|)^(c^2)) :
    let D := regionK (c^2) K uIn
    let f := fun q => φ q-phi c q
    ContDiffOn ℝ 1 (scalarForcing D r c) D ∧
      EqOn (scalarForcing D r c)
        (fun q => 2*r q*partialU D (partialV D f) q+
          partialU D r q*partialV D f q+partialV D r q*partialU D f q) D := by
  intro D f
  have H := c2phiE_source hΛ hc hc1 hK huIn hC hsmall hP1 hs hΓ hp hq hrr hφ3 hΩ
  have hdata := c2phiE_sourceCentre hK huIn hP1 hC hs hrr hΓ
  have hD0 : D ⊆ D0 := regionK_subset_D0 hK
  have hf3 : ContDiffOn ℝ 3 f D := hφ3.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 3 (phi c) D0).mono hD0)
  have hjets := (regionI_scalarJets_of_p1 hK huIn hP1 hs hdata).1
  have he : EqOn (scalarForcing D r c)
      (fun q => 2*r q*partialU D (partialV D f) q+
        partialU D r q*partialV D f q+partialV D r q*partialU D f q) D := by
    intro q hqD
    change scalarForcing D r c q = 2*r q*partialU D (partialV D f) q+partialU D r q*partialV D f q+partialV D r q*partialU D f q
    by_cases hdg : q.1 = q.2
    · have hr0 : r q = 0 := (hdata.1 q hqD).2.mpr hdg
      have hb := (H q hqD).2.1
      rw [hr0,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul] at hb
      have hF0 : scalarForcing D r c q = 0 := abs_nonpos_iff.mp hb
      have eq : q = (q.1,q.1) := Prod.ext rfl hdg.symm
      have hj := hjets q.1 (eq ▸ hqD)
      have ha : partialU D f q = 0 := by rw [eq]; exact hj.1
      have hb : partialV D f q = 0 := by rw [eq]; exact hj.2.1
      rw [hF0,hr0,ha,hb]
      ring
    · exact (rr63aC1_differenceWave hs hD0 hqD (lt_of_le_of_ne hqD.2.2.1 hdg)).symm
  have hr1 : ContDiffOn ℝ 1 r D := hs.2.2.2.1.of_le (by norm_num)
  have hru1 : ContDiffOn ℝ 1 (partialU D r) D :=
    (contDiffOn_partialU (n := 2) hs.2.2.2.1 hs.2.1).of_le (by norm_num)
  have hrv1 : ContDiffOn ℝ 1 (partialV D r) D :=
    (contDiffOn_partialV (n := 2) hs.2.2.2.1 hs.2.1).of_le (by norm_num)
  have hfu1 : ContDiffOn ℝ 1 (partialU D f) D :=
    (contDiffOn_partialU (n := 2) hf3 hs.2.1).of_le (by norm_num)
  have hfv1 : ContDiffOn ℝ 1 (partialV D f) D :=
    (contDiffOn_partialV (n := 2) hf3 hs.2.1).of_le (by norm_num)
  have hfuv1 := contDiffOn_partialU (n := 1) (contDiffOn_partialV (n := 2) hf3 hs.2.1) hs.2.1
  have h2r : ContDiffOn ℝ 1 (fun q => 2*r q) D := contDiffOn_const.mul hr1
  have hreg : ContDiffOn ℝ 1 (fun q => 2*r q*partialU D (partialV D f) q+
        partialU D r q*partialV D f q+partialV D r q*partialU D f q) D := by
    simpa only [Pi.add_def,Pi.mul_def] using
      ((h2r.mul hfuv1).add (hru1.mul hfv1)).add (hrv1.mul hfu1)
  exact ⟨hreg.congr (fun q hqD => he hqD),he⟩

end CriticalCollapse.Ria279
