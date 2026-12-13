module

public import CriticalCollapse.Proofs.BondiS210.Second

@[expose] public section

namespace CriticalCollapse.BondiS210

open Set Mg155 Cont180 Mixed204

section W3v

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D P : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
variable (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ)
  (hSU0 : UniqueDiffOn ℝ (P \ centerLine)) (hP : P ⊆ D)
  (hpast : ∀ p ∈ P, ∀ q ∈ domainOfDependence R, q.1 ≤ p.1 → q.2 ≤ p.2 → q ∈ P)
  (hv : ∀ q ∈ P, 0 < partialV D r q)
  (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
include hΛ h hSU0 hP hpast hv hf

/-- Graph node MG-W3V#bondi-forms, the Schwarz clause
(intermediate), on `Φ(P \ Γ)`: `∂_u∂_r X = ∂_r² w`. Proof: both sides are the double-null
expressions `L(M(Mφ))` and `M(M(Lφ))` of `mgW3v_bondiForms_secondX/W`, with the Bondi
coordinate fields `M = (∂_v r)⁻¹∂_v`, `L = (u_B')⁻¹(∂_u − (∂_u r/∂_v r)∂_v)`; they commute
(`bondiFields_commute`) on `C²` functions, applied to `φ` and to `Mφ = ∂_vφ/∂_v r`, which is
`C²` on `P \ Γ` by MG-W3V#dv3phi and MG-W3V#N-C1. -/
theorem mgW3v_bondiForms_schwarz :
    ∀ p ∈ P \ centerLine,
      partialU (bondiImage D r (P \ centerLine)) (partialV (bondiImage D r (P \ centerLine)) (bondiX D r φ (P \ centerLine)))
          (chartMap (uB D r) r p) =
        partialV (bondiImage D r (P \ centerLine)) (partialV (bondiImage D r (P \ centerLine)) (bondiW D r φ (P \ centerLine)))
          (chartMap (uB D r) r p) := by
  have hDp : P \ centerLine ⊆ D := fun q hq => hP hq.1
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h hSU0 hP hpast hv
  set S := P \ centerLine with hS
  set T := P \ centerLine with hT
  have hTS : T ⊆ S := subset_rfl
  have hTD : T ⊆ D := hTS.trans hDp
  have hTu : UniqueDiffOn ℝ T := hSU0
  have hTci : T ⊆ closure (interior T) := pastSet_subset_closure_interior (hP.trans h.2.1) hpast hSU0
  have hX := (mgW3v_bondiForms_secondX hΛ h hSU0 hP hpast hv hf).1
  have hW := (mgW3v_bondiForms_secondW hΛ h hSU0 hP hpast hv hf).1
  intro p hp
  obtain ⟨-, -, hXu, hXd⟩ := hX p hp
  obtain ⟨-, hWv, -, hWd⟩ := hW p hp
  rw [hXu, hWv]
  -- regularity
  have hsD : IsDoubleNullSolution k Λ D Ω2 r φ := h.2.2.2.2.2.1
  have hk : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast (show 1 ≤ k by have := hs.1; omega)
  have hφ2D : ContDiffOn ℝ 2 φ D := hsD.2.2.2.2.1.of_le (by exact_mod_cast hsD.1)
  have hr3D : ContDiffOn ℝ 3 r D :=
    hsD.2.2.2.1.of_le (by exact_mod_cast (show 3 ≤ k + 1 by have := hsD.1; omega))
  have hQD : ContDiffOn ℝ 1 (partialV D φ) D :=
    DoubleNull.contDiffOn_partialV (n := 1) hφ2D hsD.2.1
  have hAD : ContDiffOn ℝ 2 (partialV D r) D :=
    DoubleNull.contDiffOn_partialV (n := 2) hr3D hsD.2.1
  have dφD : ∀ q ∈ D, DifferentiableWithinAt ℝ φ D q := fun q hq =>
    hφ2D.differentiableOn (by norm_num) q hq
  have drD : ∀ q ∈ D, DifferentiableWithinAt ℝ r D q := fun q hq =>
    hr3D.differentiableOn (by norm_num) q hq
  have dQD : ∀ q ∈ D, DifferentiableWithinAt ℝ (partialV D φ) D q := fun q hq =>
    hQD.differentiableOn (by norm_num) q hq
  have dAD : ∀ q ∈ D, DifferentiableWithinAt ℝ (partialV D r) D q := fun q hq =>
    hAD.differentiableOn (by norm_num) q hq
  obtain ⟨hN, hNc, -⟩ := Ode.mgW3v_NC1 h hTD (fun q hq => hq.2)
  have hZ1 := dv2phi_C1 h hTD hTu (fun q hq => hq.2) hf
  have hQ2 : ContDiffOn ℝ 2 (partialV D φ) T := by
    have hU1 : ContDiffOn ℝ 1 (partialU T (partialV D φ)) T :=
      hNc.congr (fun q hq => by rw [Model2.partialU_subset hTD hTu hq (dQD q (hTD hq)), hN q hq])
    have hV1 : ContDiffOn ℝ 1 (partialV T (partialV D φ)) T :=
      hZ1.congr (fun q hq => Model2.partialV_subset hTD hTu hq (dQD q (hTD hq)))
    simpa using SmallSet2.loc4S_contDiffOn_of_partials hTu
      ((hQD.differentiableOn (by norm_num)).mono hTD) 1 hU1 hV1
  have hφT : ContDiffOn ℝ 2 φ T := hφ2D.mono hTD
  have hrT : ContDiffOn ℝ 3 r T := hr3D.mono hTD
  have eQ : EqOn (partialV T φ) (partialV D φ) T := fun q hq =>
    Model2.partialV_subset hTD hTu hq (dφD q (hTD hq))
  have eA : EqOn (partialV T r) (partialV D r) T := fun q hq =>
    Model2.partialV_subset hTD hTu hq (drD q (hTD hq))
  have eU : EqOn (partialU T r) (partialU D r) T := fun q hq =>
    Model2.partialU_subset hTD hTu hq (drD q (hTD hq))
  have hQT2 : ContDiffOn ℝ 2 (partialV T φ) T := hQ2.congr eQ
  have hAT2 : ContDiffOn ℝ 2 (partialV T r) T := DoubleNull.contDiffOn_partialV (n := 2) hrT hTu
  have hUT2 : ContDiffOn ℝ 2 (partialU T r) T := DoubleNull.contDiffOn_partialU (n := 2) hrT hTu
  have hc1 : ContDiffOn ℝ 1 (bondiC D r) S :=
    (bondiC_contDiffOn h hP hpast).of_le hk
  have hA0 : ∀ q ∈ T, partialV T r q ≠ 0 := fun q hq => by
    rw [eA hq]; exact (hv q (hTS hq).1).ne'
  have hc0 : ∀ q ∈ T, bondiC D r q ≠ 0 := fun q hq => (hcd q (hTS hq)).2.ne'
  have hcvT : ∀ q ∈ T, partialV T (bondiC D r) q = 0 := fun q hq => by
    rw [Model2.partialV_subset hTS hTu hq (hcv q (hTS hq)).1]; exact (hcv q (hTS hq)).2
  have hd1 : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 f T → ∀ q ∈ T, DifferentiableWithinAt ℝ f T q :=
    fun hf q hq => hf.differentiableOn (by norm_num) q hq
  have hrc : ∀ q ∈ T, partialU T (partialV T r) q = partialV T (partialU T r) q := fun q hq =>
    DoubleNull.partialU_partialV_comm (hrT.of_le (by norm_num)) hTu hq (hTci hq)
  -- the two Bondi fields commute on `φ` (everywhere on `T`) and on `Mφ` (at `p`)
  set g : ℝ × ℝ → ℝ := fun q => partialV T φ q / partialV T r q with hg
  have hg2 : ContDiffOn ℝ 2 g T := hQT2.div hAT2 hA0
  have hcommφ : ∀ q ∈ T,
      (partialU T g q - partialU T r q / partialV T r q * partialV T g q) / bondiC D r q =
        partialV T (fun p => (partialU T φ p - partialU T r p / partialV T r p * partialV T φ p) /
          bondiC D r p) q / partialV T r q := fun q hq =>
    bondiFields_commute (hTu q hq)
      (hd1 (DoubleNull.contDiffOn_partialU (n := 1) hφT hTu) q hq)
      (hd1 (DoubleNull.contDiffOn_partialV (n := 1) hφT hTu) q hq)
      (hd1 (hAT2.of_le (by norm_num)) q hq) (hd1 (hUT2.of_le (by norm_num)) q hq)
      (hd1 (hc1.mono hTS) q hq) (hA0 q hq) (hc0 q hq) (hcvT q hq)
      (DoubleNull.partialU_partialV_comm hφT hTu hq (hTci hq)) (hrc q hq)
  have hcommg := bondiFields_commute (f := g) (hTu p hp)
      (hd1 (DoubleNull.contDiffOn_partialU (n := 1) hg2 hTu) p hp)
      (hd1 (DoubleNull.contDiffOn_partialV (n := 1) hg2 hTu) p hp)
      (hd1 (hAT2.of_le (by norm_num)) p hp) (hd1 (hUT2.of_le (by norm_num)) p hp)
      (hd1 (hc1.mono hTS) p hp) (hA0 p hp) (hc0 p hp) (hcvT p hp)
      (DoubleNull.partialU_partialV_comm hg2 hTu hp (hTci hp)) (hrc p hp)
  -- Claim A: `G₁ = M(Mφ)` on `T`
  have hA : EqOn (fun q => partialV D (partialV D φ) q / partialV D r q ^ 2 -
      partialV D φ q * partialV D (partialV D r) q / partialV D r q ^ 3)
      (fun q => partialV T g q / partialV T r q) T := by
    intro q hq
    have e1 : partialV T g q = partialV T (fun q => partialV D φ q / partialV D r q) q :=
      Calc.partialV_congr (fun y hy => by simp only [hg, eQ hy, eA hy]) hq
    have hAq : partialV D r q ≠ 0 := (hv q (hTS hq).1).ne'
    simp only
    rw [e1, Cont180.partialV_div' (hTu q hq) hAq ((dQD q (hTD hq)).mono hTD)
      ((dAD q (hTD hq)).mono hTD), Model2.partialV_subset hTD hTu hq (dQD q (hTD hq)),
      Model2.partialV_subset hTD hTu hq (dAD q (hTD hq)), eA hq]
    field_simp
  -- Claim B: `G_w¹ = M(Lφ)` on `T`
  have hφS : ContDiffOn ℝ 2 φ S := hs.2.2.2.2.1.of_le (by exact_mod_cast hs.1)
  have hr3S : ContDiffOn ℝ 3 r S :=
    hs.2.2.2.1.of_le (by exact_mod_cast (show 3 ≤ k + 1 by have := hs.1; omega))
  have hGwS : ContDiffOn ℝ 1 (fun q => (partialU S φ q - partialU S r q / partialV S r q *
      partialV S φ q) / bondiC D r q) S :=
    ((DoubleNull.contDiffOn_partialU (n := 1) hφS hSU).sub
      (((DoubleNull.contDiffOn_partialU (n := 1) (hr3S.of_le (by norm_num)) hSU).div
        (DoubleNull.contDiffOn_partialV (n := 1) (hr3S.of_le (by norm_num)) hSU)
        (fun q hq => (hAS q hq).2.2.ne')).mul
        (DoubleNull.contDiffOn_partialV (n := 1) hφS hSU))).div hc1 (fun q hq => (hcd q hq).2.ne')
  have dφS : ∀ q ∈ S, DifferentiableWithinAt ℝ φ S q := fun q hq =>
    hφS.differentiableOn (by norm_num) q hq
  have drS : ∀ q ∈ S, DifferentiableWithinAt ℝ r S q := fun q hq =>
    hr3S.differentiableOn (by norm_num) q hq
  have hLeq : EqOn (fun q => (partialU S φ q - partialU S r q / partialV S r q *
      partialV S φ q) / bondiC D r q)
      (fun q => (partialU T φ q - partialU T r q / partialV T r q * partialV T φ q) /
        bondiC D r q) T := by
    intro q hq
    simp only [Model2.partialU_subset hTS hTu hq (dφS q (hTS hq)),
      Model2.partialV_subset hTS hTu hq (dφS q (hTS hq)),
      Model2.partialU_subset hTS hTu hq (drS q (hTS hq)),
      Model2.partialV_subset hTS hTu hq (drS q (hTS hq))]
  have hB : EqOn (fun q' => partialV S (fun q => (partialU S φ q - partialU S r q /
      partialV S r q * partialV S φ q) / bondiC D r q) q' / partialV S r q')
      (fun q' => partialV T (fun q => (partialU T φ q - partialU T r q / partialV T r q *
        partialV T φ q) / bondiC D r q) q' / partialV T r q') T := by
    intro q hq
    simp only
    rw [← Model2.partialV_subset hTS hTu hq (hGwS.differentiableOn (by norm_num) q (hTS hq)),
      Calc.partialV_congr hLeq hq, Model2.partialV_subset hTS hTu hq (drS q (hTS hq))]
  -- assemble
  rw [← Model2.partialU_subset hTD hTu hp hXd, ← Model2.partialV_subset hTD hTu hp hXd,
    Calc.partialU_congr hA hp, Calc.partialV_congr hA hp, ← eU hp, ← eA hp,
    ← Model2.partialV_subset hTS hTu hp hWd, Calc.partialV_congr hB hp,
    ← Model2.partialV_subset hTS hTu hp (drS p (hTS hp)), hcommg]
  congr 1
  exact Calc.partialV_congr hcommφ hp


end W3v

end CriticalCollapse.BondiS210
