module

public import CriticalCollapse.Proofs.RrChainC.FirstStripBondiContinuity
public import CriticalCollapse.Proofs.RrChainC.SeamContinuity
public import CriticalCollapse.Proofs.DoubleNull.GT32
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section
namespace CriticalCollapse.RrChainC

open Set DoubleNull Gt36

private theorem radialRestrictionReparam
    {E B D : Set (ℝ × ℝ)} {I J K : Set ℝ}
    {F Fi : ℝ → ℝ} {r rHat f fHat : ℝ × ℝ → ℝ}
    (C : IsNullReparam 4 id id F Fi I I J K B D)
    (hSub : B ⊆ E) (hB : UniqueDiffOn ℝ B)
    (hr : ContDiffOn ℝ 1 r E)
    (hrHat : ∀ q ∈ B, rHat (q.1,F q.2) = r q)
    (hfHat : ∀ q ∈ B, fHat (q.1,F q.2) = f q)
    (k : ℕ) (hDiff : ∀ i < k, ContDiffOn ℝ 1 ((radialOperator E r)^[i] f) E) :
    ∀ q ∈ B,
      ((radialOperator D rHat)^[k] fHat) (q.1,F q.2) = ((radialOperator E r)^[k] f) q := by
  have hV {a aHat : ℝ × ℝ → ℝ} (ha : ContDiffOn ℝ 1 a E)
      (haHat : ∀ q ∈ B, aHat (q.1,F q.2) = a q)
      (q : ℝ × ℝ) (hq : q ∈ B) :
      partialV D aHat (q.1,F q.2) = derivWithin Fi K (F q.2)*partialV E a q := by
    have R := (partials_r_of_reparam (k := 3) C (by norm_num) hB
      (ha.mono hSub) haHat hq).2
    rw [Model2.partialV_subset hSub hB hq (ha.differentiableOn (by norm_num) _ (hSub hq))] at R
    exact R
  induction k with
  | zero => simpa only [Function.iterate_zero, id_eq] using hfHat
  | succ k ih =>
    have hprev := ih (fun i hi => hDiff i (hi.trans (Nat.lt_succ_self k)))
    intro q hq
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    change (partialV D rHat (q.1,F q.2))⁻¹ *
        partialV D ((radialOperator D rHat)^[k] fHat) (q.1,F q.2) =
      (partialV E r q)⁻¹ * partialV E ((radialOperator E r)^[k] f) q
    rw [hV hr hrHat q hq, hV (hDiff k (Nat.lt_succ_self k)) hprev q hq,
      mul_inv_rev]
    have hFi : derivWithin Fi K (F q.2) ≠ 0 :=
      (C.hg.symm.derivWithin_pos (by norm_num) (C.hg.mapsTo (C.sub hq).2)).ne'
    calc
      _ = ((partialV E r q)⁻¹ *
          partialV E ((radialOperator E r)^[k] f) q) *
          ((derivWithin Fi K (F q.2))⁻¹ * derivWithin Fi K (F q.2)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hFi,mul_one]

private theorem waveRadialRegularity
    {E : Set (ℝ × ℝ)} {Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ E Ω r φ)
    (hClosure : E ⊆ closure (interior E))
    (hr : ∀ q ∈ E, 0 < r q) (hv : ∀ q ∈ E, 0 < partialV E r q) :
    ContDiffOn ℝ 2 (radialOperator E r (partialU E φ)) E := by
  have hE := hSol.2.1
  have hr₄ := hSol.2.2.2.1
  have hφ := hSol.2.2.2.2.1
  have hrv : ContDiffOn ℝ 3 (partialV E r) E := contDiffOn_partialV hr₄ hE
  have hru : ContDiffOn ℝ 3 (partialU E r) E := contDiffOn_partialU hr₄ hE
  have hφv : ContDiffOn ℝ 2 (partialV E φ) E := contDiffOn_partialV hφ hE
  have hφu : ContDiffOn ℝ 2 (partialU E φ) E := contDiffOn_partialU hφ hE
  have hφwave : EqOn (partialV E (partialU E φ))
      (fun q => -(partialU E r q * partialV E φ q +
        partialV E r q * partialU E φ q)/(2*r q)) E := by
    intro q hq
    have hWave := (hSol.2.2.2.2.2.2 q hq).1
    rw [← partialU_partialV_comm (hφ.of_le (by norm_num)) hE hq (hClosure hq)]
    apply (eq_div_iff (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (hr q hq).ne')).2
    nlinarith only [hWave]
  have hWaveRegular : ContDiffOn ℝ 2 (partialV E (partialU E φ)) E := by
    refine ContDiffOn.congr ?_ hφwave
    exact (((hru.of_le (by norm_num)).mul hφv).add
      ((hrv.of_le (by norm_num)).mul hφu)).neg.div
      (contDiffOn_const.mul (hr₄.of_le (by norm_num)))
      (fun q hq => mul_ne_zero (by norm_num) (hr q hq).ne')
  exact ((hrv.of_le (by norm_num)).inv (fun q hq => (hv q hq).ne')).mul hWaveRegular

/-- RR-64-B2-SEAM and RR-F1-CH (C23 §6.2, T5). The actual corrected
side Bondi fields and their first three radial iterates pull back to
those of the full physical solution. The mixed wave equation gives the
regularity needed for the third radial derivative of the incoming
scalar derivative. -/
theorem rr64b2Seam_bondiCorrectedPullback
    {E B D : Set (ℝ × ℝ)} {I J K : Set ℝ} {F Fi : ℝ → ℝ}
    {Ω r φ ΩHat rHat φHat : ℝ × ℝ → ℝ} {Λ : ℝ}
    (C : IsNullReparam 4 id id F Fi I I J K B D)
    (hSub : B ⊆ E) (hB : UniqueDiffOn ℝ B)
    (hSol : IsDoubleNullSolution 3 Λ E Ω r φ)
    (hClosure : E ⊆ closure (interior E))
    (hr : ∀ q ∈ E, 0 < r q) (hv : ∀ q ∈ E, 0 < partialV E r q)
    (hΩHat : ∀ q ∈ B, ΩHat (q.1,F q.2) = derivWithin Fi K (F q.2)*Ω q)
    (hrHat : ∀ q ∈ B, rHat (q.1,F q.2) = r q)
    (hφHat : ∀ q ∈ B, φHat (q.1,F q.2) = φ q)
    (k : ℕ) (hk : k ≤ 3) :
    ∀ q ∈ B,
      ((radialOperator D rHat)^[k] (bondiGamma D ΩHat rHat)) (q.1,F q.2) =
        ((radialOperator E r)^[k] (bondiGamma E Ω r)) q ∧
      ((radialOperator D rHat)^[k] (bondiGammabar D rHat)) (q.1,F q.2) =
        ((radialOperator E r)^[k] (bondiGammabar E r)) q ∧
      ((radialOperator D rHat)^[k] φHat) (q.1,F q.2) = ((radialOperator E r)^[k] φ) q ∧
      ((radialOperator D rHat)^[k] (partialU D φHat)) (q.1,F q.2) =
        ((radialOperator E r)^[k] (partialU E φ)) q := by
  have hE := hSol.2.1
  have hr₁ : ContDiffOn ℝ 1 r E := hSol.2.2.2.1.of_le (by norm_num)
  have hφ₁ : ContDiffOn ℝ 1 φ E := hSol.2.2.2.2.1.of_le (by norm_num)
  have hrv : ContDiffOn ℝ 3 (partialV E r) E := contDiffOn_partialV hSol.2.2.2.1 hE
  have hNZ (q : ℝ × ℝ) (hq : q ∈ E) : partialV E r q ≠ 0 := (hv q hq).ne'
  obtain ⟨_,hγ,hγb,hφ⟩ := gt36_forward_regularity hSol hv
  have hU {f fHat : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 1 f E)
      (hData : ∀ q ∈ B, fHat (q.1,F q.2) = f q) (q : ℝ × ℝ) (hq : q ∈ B) :
      partialU D fHat (q.1,F q.2) = partialU E f q := by
    have R := (partials_r_of_reparam (k := 3) C (by norm_num) hB
      (hf.mono hSub) hData hq).1
    have hId := (hasDerivWithinAt_id q.1 I).derivWithin (C.hf.uniqueDiffOn _ (C.sub hq).1)
    simpa only [id_eq,hId,one_mul,Model2.partialU_subset hSub hB hq
      (hf.differentiableOn (by norm_num) _ (hSub hq))] using R
  have hΓ (q : ℝ × ℝ) (hq : q ∈ B) :
      bondiGamma D ΩHat rHat (q.1,F q.2) = bondiGamma E Ω r q := by
    have hR := (partials_r_of_reparam (k := 3) C (by norm_num) hB
      (hr₁.mono hSub) hrHat hq).2
    have hFi : derivWithin Fi K (F q.2) ≠ 0 :=
      (C.hg.symm.derivWithin_pos (by norm_num) (C.hg.mapsTo (C.sub hq).2)).ne'
    unfold bondiGamma
    rw [hΩHat q hq,show partialV D rHat (q.1,F q.2) = _ from hR,
      Model2.partialV_subset hSub hB hq (hr₁.differentiableOn (by norm_num) _ (hSub hq))]
    exact (rrF1Ch_bondiQuotients (ru := partialU E r q) hFi).1
  have hΓb (q : ℝ × ℝ) (hq : q ∈ B) :
      bondiGammabar D rHat (q.1,F q.2) = bondiGammabar E r q :=
    congrArg (-2*·) (hU hr₁ hrHat q hq)
  have regularity {f : ℝ × ℝ → ℝ} (hf : ContDiffOn ℝ 3 f E) (i : ℕ) (hi : i < k) :
      ContDiffOn ℝ 1 ((radialOperator E r)^[i] f) E :=
    (rr64b2Seam_radialRegularity hE 3 hrv hf hNZ i (hi.le.trans hk)).of_le
      (by exact_mod_cast (show 1 ≤ (3-i : ℕ) by omega))
  have hnφ : ContDiffOn ℝ 2 (partialU E φ) E := contDiffOn_partialU hφ hE
  have nφRegularity (i : ℕ) (hi : i < k) :
      ContDiffOn ℝ 1 ((radialOperator E r)^[i] (partialU E φ)) E := by
    cases i with
    | zero => simpa only [Function.iterate_zero, id_eq] using hnφ.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
    | succ i =>
      rw [Function.iterate_succ_apply]
      exact (rr64b2Seam_radialRegularity hE 2 (hrv.of_le (by norm_num))
        (waveRadialRegularity hSol hClosure hr hv) hNZ i (by omega)).of_le
          (by exact_mod_cast (show 1 ≤ (2-i : ℕ) by omega))
  intro q hq
  exact ⟨radialRestrictionReparam C hSub hB hr₁ hrHat hΓ k (regularity hγ) q hq,
    radialRestrictionReparam C hSub hB hr₁ hrHat hΓb k (regularity hγb) q hq,
    radialRestrictionReparam C hSub hB hr₁ hrHat hφHat k (regularity hφ) q hq,
    radialRestrictionReparam C hSub hB hr₁ hrHat (hU hφ₁ hφHat) k nφRegularity q hq⟩

/-- RR-64-B2-SEAM (C23 §6.2). The four corrected-side Bondi traces
at each order through three converge jointly to their common physical
values. Either side can be used even at a boundary point of the strip. -/
theorem rr64b2Seam_bondiJointTraces
    {E B D : Set (ℝ × ℝ)} {I J K : Set ℝ} {F Fi : ℝ → ℝ}
    {Ω r φ ΩHat rHat φHat : ℝ × ℝ → ℝ} {Λ : ℝ}
    (C : IsNullReparam 4 id id F Fi I I J K B D)
    (hSub : B ⊆ E) (hB : UniqueDiffOn ℝ B)
    (hSol : IsDoubleNullSolution 3 Λ E Ω r φ)
    (hClosure : E ⊆ closure (interior E))
    (hr : ∀ q ∈ E, 0 < r q) (hv : ∀ q ∈ E, 0 < partialV E r q)
    (hΩHat : ∀ q ∈ B, ΩHat (q.1,F q.2) = derivWithin Fi K (F q.2)*Ω q)
    (hrHat : ∀ q ∈ B, rHat (q.1,F q.2) = r q)
    (hφHat : ∀ q ∈ B, φHat (q.1,F q.2) = φ q)
    (k : ℕ) (hk : k ≤ 3) {p : ℝ × ℝ} (hp : p ∈ E) :
    Filter.Tendsto (fun q : ℝ × ℝ =>
        ((radialOperator D rHat)^[k] (bondiGamma D ΩHat rHat)) (q.1,F q.2))
      (nhdsWithin p B) (nhds (((radialOperator E r)^[k] (bondiGamma E Ω r)) p)) ∧
    Filter.Tendsto (fun q : ℝ × ℝ =>
        ((radialOperator D rHat)^[k] (bondiGammabar D rHat)) (q.1,F q.2))
      (nhdsWithin p B) (nhds (((radialOperator E r)^[k] (bondiGammabar E r)) p)) ∧
    Filter.Tendsto (fun q : ℝ × ℝ => ((radialOperator D rHat)^[k] φHat) (q.1,F q.2))
      (nhdsWithin p B) (nhds (((radialOperator E r)^[k] φ) p)) ∧
    Filter.Tendsto (fun q : ℝ × ℝ =>
        ((radialOperator D rHat)^[k] (partialU D φHat)) (q.1,F q.2))
      (nhdsWithin p B) (nhds (((radialOperator E r)^[k] (partialU E φ)) p)) := by
  obtain ⟨hγ,hγb,hP,hN⟩ := rr64b2Seam_bondiPhysicalContinuity hSol hClosure hr hv k hk
  have hEq := rr64b2Seam_bondiCorrectedPullback C hSub hB hSol hClosure hr hv
    hΩHat hrHat hφHat k hk
  refine ⟨((hγ p hp).mono hSub).tendsto.congr' ?_, ((hγb p hp).mono hSub).tendsto.congr' ?_,
    ((hP p hp).mono hSub).tendsto.congr' ?_, ((hN p hp).mono hSub).tendsto.congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with q hq using (hEq q hq).1.symm
  · filter_upwards [self_mem_nhdsWithin] with q hq using (hEq q hq).2.1.symm
  · filter_upwards [self_mem_nhdsWithin] with q hq using (hEq q hq).2.2.1.symm
  · filter_upwards [self_mem_nhdsWithin] with q hq using (hEq q hq).2.2.2.symm

end CriticalCollapse.RrChainC
