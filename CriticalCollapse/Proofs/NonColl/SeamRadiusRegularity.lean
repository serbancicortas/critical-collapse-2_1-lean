module

public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.GtMisc.Raychaudhuri
public import CriticalCollapse.Proofs.NonColl.FullWidth

@[expose] public section

namespace CriticalCollapse.NonColl

open Set Filter
open scoped Topology

private theorem contDiffOn_succ_of_partials
    {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {k : ℕ}
    (hD : UniqueDiffOn ℝ D) (hf : DifferentiableOn ℝ f D)
    (hU : ContDiffOn ℝ k (partialU D f) D) (hV : ContDiffOn ℝ k (partialV D f) D) :
    ContDiffOn ℝ (k + 1 : ℕ) f D := by
  have h : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) f D := by
    refine (contDiffOn_succ_iff_fderivWithin hD).2 ⟨hf, by simp, ?_⟩
    exact ((hU.smul contDiffOn_const).add (hV.smul contDiffOn_const)).congr
      (fun q _ => Calc.fderivWithin_eq_partials D f q)
  exact_mod_cast h

/-- Graph nodes SEAM-C3-S1 and SEAM-C3-RI (RR64B-CLOSE §§2.3–2.4).
On a common classical C² solution, C³ scalar and squared lapse give
joint C⁴ radius. The two Raychaudhuri equations and the radius wave
equation determine all entries of the within-domain Hessian in C². -/
theorem seam_radiusRegularity
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hDinterior : D ⊆ closure (interior D))
    (hΩ : ContDiffOn ℝ 3 Ω D) (hφ : ContDiffOn ℝ 3 φ D) :
    ContDiffOn ℝ 4 r D := by
  have hD := hsol.2.1
  have hr : ContDiffOn ℝ 3 r D := hsol.2.2.2.1
  have hlog := hΩ.log (fun q hq => (hsol.2.2.2.2.2.1 q hq).ne')
  have hru := Calc.contDiffOn_partialU hD (n := 2) hr
  have hrv := Calc.contDiffOn_partialV hD (n := 2) hr
  have huu : ContDiffOn ℝ 2 (partialU D (partialU D r)) D :=
    (((Calc.contDiffOn_partialU hD (n := 2) hlog).mul hru).sub
      ((hr.of_le (by norm_num)).mul ((Calc.contDiffOn_partialU hD (n := 2) hφ).pow 2))).congr
        (fun q hq => (GtMisc.gt22_pureRadius_equations hsol hq).1)
  have hvv : ContDiffOn ℝ 2 (partialV D (partialV D r)) D :=
    (((Calc.contDiffOn_partialV hD (n := 2) hlog).mul hrv).sub
      ((hr.of_le (by norm_num)).mul ((Calc.contDiffOn_partialV hD (n := 2) hφ).pow 2))).congr
        (fun q hq => (GtMisc.gt22_pureRadius_equations hsol hq).2)
  have huv : ContDiffOn ℝ 2 (partialU D (partialV D r)) D := by
    have hsource : ContDiffOn ℝ 2 (fun q => (Λ / 2) * (Ω q * r q)) D :=
      contDiffOn_const.mul ((hΩ.mul hr).of_le (by norm_num))
    apply hsource.congr
    intro q hq
    linarith only [(hsol.2.2.2.2.2.2 q hq).2.1]
  have hvu : ContDiffOn ℝ 2 (partialV D (partialU D r)) D :=
    huv.congr (fun q hq => Calc.partialV_partialU_comm hD hDinterior
      (hr.of_le (by norm_num)) hq)
  have hru3 := contDiffOn_succ_of_partials hD (hru.differentiableOn (by norm_num)) huu hvu
  have hrv3 := contDiffOn_succ_of_partials hD (hrv.differentiableOn (by norm_num)) huv hvv
  exact contDiffOn_succ_of_partials hD (hr.differentiableOn (by norm_num)) hru3 hrv3

/-- Graph nodes SEAM-C3-S1 and SEAM-C3-RI (RR64B-CLOSE §§2.3–2.4).
Pasting the scalar and squared lapse of the common C² solution upgrades
the solution on the same domain to the frozen classical C³ carrier. -/
theorem seam_classicalSolution
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hDinterior : D ⊆ closure (interior D))
    (hΩ : ContDiffOn ℝ 3 Ω D) (hφ : ContDiffOn ℝ 3 φ D) :
    IsDoubleNullSolution 3 Λ D Ω r φ :=
  ⟨by norm_num, hsol.2.1, hΩ, seam_radiusRegularity hsol hDinterior hΩ hφ, hφ,
    hsol.2.2.2.2.2.1, hsol.2.2.2.2.2.2⟩

private theorem tendsto_mixedJet_of_restrict
    {D S : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hSD : S ⊆ D) (hS : UniqueDiffOn ℝ S) (hD : UniqueDiffOn ℝ D)
    (hp : p ∈ D) {i j : ℕ} (hf : ContDiffOn ℝ (i + j : ℕ) f D) :
    Tendsto ((partialU S)^[i] ((partialV S)^[j] f)) (𝓝[S] p)
      (𝓝 (((partialU D)^[i] ((partialV D)^[j] f)) p)) := by
  have hV := Calc.contDiffOn_iterate_partialV hD j i hf
  have hUV := GGGou2.contDiffOn_iterate_partialU hD i 0 (by simpa using hV)
  apply ((hUV.continuousOn p hp).mono hSD).congr'
  filter_upwards [self_mem_nhdsWithin (a := p) (s := S)] with q hq
  exact (mainNoncollapsing_mixedJetRestrict hSD hS hD i j hf hq).symm

/-- Graph nodes SEAM-C3-S1 and SEAM-C3-RI (RR64B-CLOSE §§2.3–2.4),
final pasting step. Once the scalar and log lapse are C³ on the common
domain, every side has the same scalar and log-lapse jet limits through
total order three and radius jet limits through total order four. All
limits are the corresponding within-domain jets of the common solution. -/
theorem seam_classicalSolutionAndTraces
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hDinterior : D ⊆ closure (interior D))
    (hL : ContDiffOn ℝ 3 (fun q => Real.log (Ω q)) D) (hφ : ContDiffOn ℝ 3 φ D) :
    IsDoubleNullSolution 3 Λ D Ω r φ ∧
    ∀ S ⊆ D, UniqueDiffOn ℝ S → ∀ p ∈ D,
      (∀ i j : ℕ, i + j ≤ 3 →
        Tendsto ((partialU S)^[i] ((partialV S)^[j] φ)) (𝓝[S] p)
          (𝓝 (((partialU D)^[i] ((partialV D)^[j] φ)) p)) ∧
        Tendsto ((partialU S)^[i] ((partialV S)^[j] (fun q => Real.log (Ω q)))) (𝓝[S] p)
          (𝓝 (((partialU D)^[i] ((partialV D)^[j] (fun q => Real.log (Ω q)))) p))) ∧
      (∀ i j : ℕ, i + j ≤ 4 →
        Tendsto ((partialU S)^[i] ((partialV S)^[j] r)) (𝓝[S] p)
          (𝓝 (((partialU D)^[i] ((partialV D)^[j] r)) p))) := by
  have hΩ : ContDiffOn ℝ 3 Ω D :=
    hL.exp.congr (fun q hq => (Real.exp_log (hsol.2.2.2.2.2.1 q hq)).symm)
  have hc := seam_classicalSolution hsol hDinterior hΩ hφ
  refine ⟨hc, ?_⟩
  intro S hSD hS p hp
  refine ⟨fun i j hij => ⟨?_, ?_⟩, fun i j hij => ?_⟩
  · exact tendsto_mixedJet_of_restrict hSD hS hc.2.1 hp (hφ.of_le (by exact_mod_cast hij))
  · exact tendsto_mixedJet_of_restrict hSD hS hc.2.1 hp (hL.of_le (by exact_mod_cast hij))
  · exact tendsto_mixedJet_of_restrict hSD hS hc.2.1 hp
      (hc.2.2.2.1.of_le (by exact_mod_cast hij))

end CriticalCollapse.NonColl
