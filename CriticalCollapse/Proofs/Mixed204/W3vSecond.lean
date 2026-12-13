module

public import CriticalCollapse.Proofs.MassGap194.W3vFirst
public import CriticalCollapse.Proofs.Dv3phi159.Main
public import CriticalCollapse.Proofs.Ode.MgW3vNC1
public import CriticalCollapse.Proofs.SmallSet2.Loc4S
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.Mixed204

open Set Mg155 Cont180 MassGap194

/-- `Δ_p ∖ Γ = {0 ≤ u < v ≤ a}`. -/
lemma mem_deltaT {a : ℝ} {q : ℝ × ℝ} :
    q ∈ deltaP a \ centerLine ↔ 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ a := by
  rw [mem_sdiff, mem_deltaP_iff]
  simp only [centerLine, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨h1, h2, h3, -⟩, h5⟩
    exact ⟨h1, lt_of_le_of_ne h2 h5, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2.le, h3, by linarith⟩, h2.ne⟩

/-- `Δ_p ∖ Γ` is convex. -/
lemma deltaT_convex {a : ℝ} : Convex ℝ (deltaP a \ centerLine) := by
  intro x hx y hy s t hs ht hst
  rw [mem_deltaT] at hx hy ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hpos : 0 < s * (x.2 - x.1) + t * (y.2 - y.1) := by
    rcases eq_or_lt_of_le hs with h0 | h0
    · subst h0
      have : t = 1 := by linarith
      subst this; nlinarith
    · nlinarith [mul_pos h0 (sub_pos.2 hx.2.1), mul_nonneg ht (sub_nonneg.2 hy.2.1.le)]
  refine ⟨by nlinarith [mul_nonneg hs hx.1, mul_nonneg ht hy.1], by linarith, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hx.2.2 hs, mul_le_mul_of_nonneg_left hy.2.2 ht]

/-- `Δ_p ∖ Γ` has nonempty interior. -/
lemma deltaT_interior_nonempty {a : ℝ} (ha : 0 < a) : (interior (deltaP a \ centerLine)).Nonempty := by
  refine ⟨(a / 3, 2 * a / 3), mem_interior.2 ⟨{q | 0 < q.1 ∧ q.1 < q.2 ∧ q.2 < a}, ?_, ?_, ?_⟩⟩
  · intro q hq
    rw [mem_deltaT]
    exact ⟨hq.1.le, hq.2.1, hq.2.2.le⟩
  · exact (isOpen_lt continuous_const continuous_fst).inter
      ((isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_snd continuous_const))
  · exact ⟨by simp only; linarith, by simp only; linarith, by simp only; linarith⟩

/-- `Δ_p ∖ Γ` has unique derivatives (it is convex with nonempty interior). -/
lemma deltaT_uniqueDiffOn {a : ℝ} (ha : 0 < a) : UniqueDiffOn ℝ (deltaP a \ centerLine) :=
  uniqueDiffOn_convex deltaT_convex (deltaT_interior_nonempty ha)

/-- Every point of `Δ_p ∖ Γ` lies in the closure of its interior. -/
lemma deltaT_subset_closure_interior {a : ℝ} (ha : 0 < a) :
    deltaP a \ centerLine ⊆ closure (interior (deltaP a \ centerLine)) := by
  rw [deltaT_convex.closure_interior_eq_closure_of_nonempty_interior (deltaT_interior_nonempty ha)]
  exact subset_closure

/-- `Δ_p ∖ Γ` is a neighbourhood within `Δ_p` of each of its points. -/
lemma deltaT_mem_nhdsWithin {a : ℝ} {p : ℝ × ℝ} (hp : p ∈ deltaP a \ centerLine) :
    deltaP a \ centerLine ∈ nhdsWithin p (deltaP a) := by
  have hc : IsClosed centerLine := isClosed_eq continuous_fst continuous_snd
  exact inter_mem_nhdsWithin _ (hc.isOpen_compl.mem_nhds hp.2)

section W3v

variable {k : ℕ} {Λ R : ℝ} {φd : ℝ → ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ} {a : ℝ}
variable (hΛ : Λ < 0) (h : IsDevelopment k Λ R φd D Ω2 r φ) (ha : 0 < a)
  (hDp : deltaP a ⊆ D) (hv : ∀ q ∈ deltaP a, 0 < partialV D r q)
  (hf : ContDiffOn ℝ 3 φd (Icc 0 R))
include hΛ h ha hDp hv

/-- A Bondi field that is the pull-back of a field `G` continuous on `T ⊆ Δ_p` is continuous
on `Φ(T)`. -/
lemma bondi_continuousOn_of_pull_sub {T : Set (ℝ × ℝ)} {F G : ℝ × ℝ → ℝ}
    (hTS : T ⊆ deltaP a) (hG : ContinuousOn G T)
    (hFG : ∀ p ∈ T, F (chartMap (uB D r) r p) = G p) :
    ContinuousOn F (chartMap (uB D r) r '' T) := by
  obtain ⟨-, -, hinj, hΨ, -⟩ := bondi_ctx hΛ h ha hDp hv
  have hΨc := hΨ.continuousOn.mono (image_mono hTS)
  have hmaps : MapsTo (Function.invFunOn (chartMap (uB D r) r) (deltaP a))
      (chartMap (uB D r) r '' T) T := by
    rintro _ ⟨p, hp, rfl⟩
    rw [left_inv hΛ h ha hDp hv (hTS hp)]
    exact hp
  refine (hG.comp hΨc hmaps).congr ?_
  rintro _ ⟨p, hp, rfl⟩
  simp only [Function.comp, left_inv hΛ h ha hDp hv (hTS hp), hFG p hp]

omit hΛ hv in
include hf in
/-- MG-W3V#bondi-forms input (Steps 1–4 on `Δ_p ∖ Γ`): `Z = ∂_v²φ` is `C¹` on `Δ_p ∖ Γ`,
from MG-W3V#dv3phi (`∂_v Z` exists, is continuous, and `∂_u Z = aZ + S`) and MG-W3V#N-C1. -/
lemma dv2phi_C1 :
    ContDiffOn ℝ 1 (partialV D (partialV D φ)) (deltaP a \ centerLine) := by
  set T := deltaP a \ centerLine with hT
  have hTD : T ⊆ D := fun q hq => hDp hq.1
  have hTu : UniqueDiffOn ℝ T := deltaT_uniqueDiffOn ha
  obtain ⟨-, -, hAc, hSc, -⟩ := Ode.mgW3v_NC1 h hTD (fun q hq => hq.2)
  have hsD : IsDoubleNullSolution k Λ D Ω2 r φ := h.2.2.2.2.2.1
  have hφ2 : ContDiffOn ℝ 2 φ D := hsD.2.2.2.2.1.of_le (by exact_mod_cast hsD.1)
  have hQ1 : ContDiffOn ℝ 1 (partialV D φ) D :=
    DoubleNull.contDiffOn_partialV (n := 1) hφ2 hsD.2.1
  have hZ0 : ContinuousOn (partialV D (partialV D φ)) D :=
    (DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hQ1) hsD.2.1).continuousOn
  have hd := fun q (hq : q ∈ T) => Dv3phi159.mgW3vDv3phi h hf (hTD hq) hq.2
  have hdiff : DifferentiableOn ℝ (partialV D (partialV D φ)) T :=
    fun q hq => (hd q hq).1.mono hTD
  have hU : ContDiffOn ℝ (0 : ℕ) (partialU T (partialV D (partialV D φ))) T := by
    refine contDiffOn_zero.2 ?_
    refine ((hAc.continuousOn.mul (hZ0.mono hTD)).add hSc.continuousOn).congr ?_
    intro q hq
    rw [Model2.partialU_subset hTD hTu hq (hd q hq).1, (hd q hq).2.2.1.1]
    rfl
  have hV : ContDiffOn ℝ (0 : ℕ) (partialV T (partialV D (partialV D φ))) T := by
    refine contDiffOn_zero.2 ?_
    have hc : ContinuousOn (partialV D (partialV D (partialV D φ))) T :=
      fun q hq => ((hd q hq).2.1).mono hTD
    refine hc.congr ?_
    intro q hq
    rw [Model2.partialV_subset hTD hTu hq (hd q hq).1]
  simpa using SmallSet2.loc4S_contDiffOn_of_partials hTu hdiff 0 hU hV

include hf in
/-- Graph node MG-W3V#bondi-forms, second-order part
for `X` (intermediate), on `Φ(Δ_p ∖ Γ)`: with `Q = ∂_vφ`, `Z = ∂_v²φ`, `A = ∂_v r`,
`G₁ = Z/A² − Q ∂_vA/A³` (so `∂_r X = G₁ ∘ Φ⁻¹`), the field `∂_r X` is differentiable within
`Φ(Δ_p)` at `Φ(p)`, `∂_r²X(Φ p) = ∂_vG₁(p)/∂_v r(p)`,
`∂_u∂_rX(Φ p) = (∂_uG₁ − (∂_u r/∂_v r)∂_vG₁)(p)/u_B'`, and `∂_r²X`, `∂_u∂_rX` are continuous on
`Φ(Δ_p ∖ Γ)`. All double-null partials are within `D`. -/
theorem mgW3v_bondiForms_secondX :
    (∀ p ∈ deltaP a \ centerLine,
      DifferentiableWithinAt ℝ (partialV (bondiImage D r a) (bondiX D r φ a))
        (bondiImage D r a) (chartMap (uB D r) r p) ∧
      partialV (bondiImage D r a) (partialV (bondiImage D r a) (bondiX D r φ a))
          (chartMap (uB D r) r p) =
        partialV D (fun q => partialV D (partialV D φ) q / partialV D r q ^ 2 -
          partialV D φ q * partialV D (partialV D r) q / partialV D r q ^ 3) p /
            partialV D r p ∧
      partialU (bondiImage D r a) (partialV (bondiImage D r a) (bondiX D r φ a))
          (chartMap (uB D r) r p) =
        (partialU D (fun q => partialV D (partialV D φ) q / partialV D r q ^ 2 -
            partialV D φ q * partialV D (partialV D r) q / partialV D r q ^ 3) p -
          partialU D r p / partialV D r p *
            partialV D (fun q => partialV D (partialV D φ) q / partialV D r q ^ 2 -
              partialV D φ q * partialV D (partialV D r) q / partialV D r q ^ 3) p) /
          bondiC D r p ∧
      DifferentiableWithinAt ℝ (fun q => partialV D (partialV D φ) q / partialV D r q ^ 2 -
          partialV D φ q * partialV D (partialV D r) q / partialV D r q ^ 3) D p) ∧
    ContinuousOn (partialV (bondiImage D r a) (partialV (bondiImage D r a) (bondiX D r φ a)))
      (chartMap (uB D r) r '' (deltaP a \ centerLine)) ∧
    ContinuousOn (partialU (bondiImage D r a) (partialV (bondiImage D r a) (bondiX D r φ a)))
      (chartMap (uB D r) r '' (deltaP a \ centerLine)) := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  set S := deltaP a with hS
  set T := deltaP a \ centerLine with hT
  have hTS : T ⊆ S := sdiff_subset
  have hTD : T ⊆ D := hTS.trans hDp
  have hTu : UniqueDiffOn ℝ T := deltaT_uniqueDiffOn ha
  have hsD : IsDoubleNullSolution k Λ D Ω2 r φ := h.2.2.2.2.2.1
  have hDu := hsD.2.1
  have hφ2 : ContDiffOn ℝ 2 φ D := hsD.2.2.2.2.1.of_le (by exact_mod_cast hsD.1)
  have hr3 : ContDiffOn ℝ 3 r D :=
    hsD.2.2.2.1.of_le (by exact_mod_cast (show 3 ≤ k + 1 by have := hsD.1; omega))
  have hQ1 : ContDiffOn ℝ 1 (partialV D φ) D := DoubleNull.contDiffOn_partialV (n := 1) hφ2 hDu
  have hA2 : ContDiffOn ℝ 2 (partialV D r) D := DoubleNull.contDiffOn_partialV (n := 2) hr3 hDu
  have hAu : ContDiffOn ℝ 2 (partialU D r) D := DoubleNull.contDiffOn_partialU (n := 2) hr3 hDu
  have hB1 : ContDiffOn ℝ 1 (partialV D (partialV D r)) D :=
    DoubleNull.contDiffOn_partialV (n := 1) hA2 hDu
  have hZ1 : ContDiffOn ℝ 1 (partialV D (partialV D φ)) T := dv2phi_C1 h ha hDp hf
  have hA0 : ∀ q ∈ S, partialV D r q ≠ 0 := fun q hq => (hv q hq).ne'
  set G1 : ℝ × ℝ → ℝ := fun q => partialV D (partialV D φ) q / partialV D r q ^ 2 -
    partialV D φ q * partialV D (partialV D r) q / partialV D r q ^ 3 with hG1
  have hG1C : ContDiffOn ℝ 1 G1 T :=
    (hZ1.div ((hA2.of_le (by norm_num)).mono hTD |>.pow 2)
      (fun q hq => pow_ne_zero 2 (hA0 q (hTS hq)))).sub
      ((hQ1.mono hTD |>.mul (hB1.mono hTD)).div ((hA2.of_le (by norm_num)).mono hTD |>.pow 3)
        (fun q hq => pow_ne_zero 3 (hA0 q (hTS hq))))
  have hdG1 : ∀ q ∈ T, DifferentiableWithinAt ℝ G1 D q := by
    intro q hq
    have hZd := (Dv3phi159.mgW3vDv3phi h hf (hTD hq) hq.2).1
    have hAd := (hA2.differentiableOn (by norm_num)) q (hTD hq)
    have hQd := (hQ1.differentiableOn (by norm_num)) q (hTD hq)
    have hBd := (hB1.differentiableOn (by norm_num)) q (hTD hq)
    have hA2d : DifferentiableWithinAt ℝ (fun q => partialV D r q ^ 2) D q := hAd.pow 2
    have hA3d : DifferentiableWithinAt ℝ (fun q => partialV D r q ^ 3) D q := hAd.pow 3
    have hQBd : DifferentiableWithinAt ℝ
        (fun q => partialV D φ q * partialV D (partialV D r) q) D q := hQd.mul hBd
    have h1 : DifferentiableWithinAt ℝ
        (fun q => partialV D (partialV D φ) q / partialV D r q ^ 2) D q :=
      dwa_div hZd hA2d (pow_ne_zero 2 (hA0 q (hTS hq)))
    have h2 : DifferentiableWithinAt ℝ
        (fun q => partialV D φ q * partialV D (partialV D r) q / partialV D r q ^ 3) D q :=
      dwa_div hQBd hA3d (pow_ne_zero 3 (hA0 q (hTS hq)))
    exact h1.sub h2
  -- `∂_r X` is the pull-back of `G₁`
  have hfirst := (mgW3v_bondiForms_firstOrder hΛ h ha hDp hv).1
  have hrd : ∀ q ∈ S, DifferentiableWithinAt ℝ r D q := fun q hq =>
    (hr3.differentiableOn (by norm_num)) q (hDp hq)
  have hEqS : ∀ p ∈ S, partialV (bondiImage D r a) (bondiX D r φ a) (chartMap (uB D r) r p) =
      G1 p := by
    intro p hp
    have hQS : EqOn (partialV S φ) (partialV D φ) S := fun q hq =>
      Model2.partialV_subset hDp hSU hq ((hφ2.differentiableOn (by norm_num)) q (hDp hq))
    have hAS' : EqOn (partialV S r) (partialV D r) S := fun q hq =>
      Model2.partialV_subset hDp hSU hq (hrd q hq)
    rw [(hfirst p hp).2, hQS hp, hAS' hp, Calc.partialV_congr hQS hp, Calc.partialV_congr hAS' hp,
      Model2.partialV_subset hDp hSU hp ((hQ1.differentiableOn (by norm_num)) p (hDp hp)),
      Model2.partialV_subset hDp hSU hp ((hA2.differentiableOn (by norm_num)) p (hDp hp))]
  have hEq : EqOn (partialV (bondiImage D r a) (bondiX D r φ a)) (bondiPullback D r a G1)
      (bondiImage D r a) := by
    rintro _ ⟨p, hp, rfl⟩
    simp only [bondiPullback, left_inv hΛ h ha hDp hv hp]
    exact hEqS p hp
  have hloc : ∀ p ∈ T,
      DifferentiableWithinAt ℝ (partialV (bondiImage D r a) (bondiX D r φ a))
        (bondiImage D r a) (chartMap (uB D r) r p) ∧
      partialV (bondiImage D r a) (partialV (bondiImage D r a) (bondiX D r φ a))
          (chartMap (uB D r) r p) = partialV D G1 p / partialV D r p ∧
      partialU (bondiImage D r a) (partialV (bondiImage D r a) (bondiX D r φ a))
          (chartMap (uB D r) r p) =
        (partialU D G1 p - partialU D r p / partialV D r p * partialV D G1 p) / bondiC D r p := by
    intro p hp
    have hpS : p ∈ S := hTS hp
    have hmem : chartMap (uB D r) r p ∈ bondiImage D r a := mem_image_of_mem _ hpS
    have hdS : DifferentiableWithinAt ℝ G1 S p := (hdG1 p hp).mono hDp
    obtain ⟨h1, h2⟩ := pull_at hΛ h ha hDp hv hpS hdS
    have hmapsΨ : MapsTo (Function.invFunOn (chartMap (uB D r) r) (deltaP a))
        (bondiImage D r a) (deltaP a) :=
      (surjOn_image (chartMap (uB D r) r) (deltaP a)).mapsTo_invFunOn
    have hdS' : DifferentiableWithinAt ℝ G1 S
        (Function.invFunOn (chartMap (uB D r) r) (deltaP a) (chartMap (uB D r) r p)) := by
      rw [left_inv hΛ h ha hDp hv hpS]; exact hdS
    have hpd : DifferentiableWithinAt ℝ (bondiPullback D r a G1) (bondiImage D r a)
        (chartMap (uB D r) r p) := hdS'.comp _ (hΨ _ hmem) hmapsΨ
    have hGv : partialV S G1 p = partialV D G1 p := Model2.partialV_subset hDp hSU hpS (hdG1 p hp)
    have hGu : partialU S G1 p = partialU D G1 p := Model2.partialU_subset hDp hSU hpS (hdG1 p hp)
    have hrv : partialV S r p = partialV D r p := Model2.partialV_subset hDp hSU hpS (hrd p hpS)
    have hru : partialU S r p = partialU D r p := Model2.partialU_subset hDp hSU hpS (hrd p hpS)
    refine ⟨hpd.congr (fun y hy => hEq hy) (hEq hmem), ?_, ?_⟩
    · rw [Calc.partialV_congr hEq hmem, h1, hGv, hrv]
    · rw [Calc.partialU_congr hEq hmem, h2, hGv, hGu, hrv, hru]
  have hcG1v : ContinuousOn (partialV D G1) T :=
    ((DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hG1C) hTu).continuousOn).congr
      (fun q hq => (Model2.partialV_subset hTD hTu hq (hdG1 q hq)).symm)
  have hcG1u : ContinuousOn (partialU D G1) T :=
    ((DoubleNull.contDiffOn_partialU (n := 0) (by simpa using hG1C) hTu).continuousOn).congr
      (fun q hq => (Model2.partialU_subset hTD hTu hq (hdG1 q hq)).symm)
  have hcA : ContinuousOn (partialV D r) T := hA2.continuousOn.mono hTD
  have hcAu : ContinuousOn (partialU D r) T := hAu.continuousOn.mono hTD
  have hcc : ContinuousOn (bondiC D r) T := fun q hq => ((hcv q (hTS hq)).1.continuousWithinAt).mono hTS
  refine ⟨fun p hp => ⟨(hloc p hp).1, (hloc p hp).2.1, (hloc p hp).2.2, hdG1 p hp⟩, ?_, ?_⟩
  · exact bondi_continuousOn_of_pull_sub hΛ h ha hDp hv hTS
      (hcG1v.div hcA (fun q hq => hA0 q (hTS hq))) (fun p hp => (hloc p hp).2.1)
  · exact bondi_continuousOn_of_pull_sub hΛ h ha hDp hv hTS
      ((hcG1u.sub ((hcAu.div hcA (fun q hq => hA0 q (hTS hq))).mul hcG1v)).div hcc
        (fun q hq => (hcd q (hTS hq)).2.ne')) (fun p hp => (hloc p hp).2.2)

include hf in
/-- Graph node MG-W3V#bondi-forms, second-order part
for `w` (intermediate), on `Φ(Δ_p ∖ Γ)`: with `G_w = (P − (∂_u r/∂_v r)Q)/u_B'` (so
`w = G_w ∘ Φ⁻¹`) and `G_w¹ = ∂_vG_w/∂_v r` (so `∂_r w = G_w¹ ∘ Φ⁻¹`), the field `∂_r w` is
differentiable within `Φ(Δ_p)` at `Φ(p)`, `∂_r²w(Φ p) = ∂_vG_w¹(p)/∂_v r(p)`,
`∂_u∂_r w(Φ p) = (∂_uG_w¹ − (∂_u r/∂_v r)∂_vG_w¹)(p)/u_B'`, and `∂_r²w`, `∂_u∂_r w` are
continuous on `Φ(Δ_p ∖ Γ)`. All double-null partials are within `Δ_p`. -/
theorem mgW3v_bondiForms_secondW :
    (∀ p ∈ deltaP a \ centerLine,
      DifferentiableWithinAt ℝ (partialV (bondiImage D r a) (bondiW D r φ a))
        (bondiImage D r a) (chartMap (uB D r) r p) ∧
      partialV (bondiImage D r a) (partialV (bondiImage D r a) (bondiW D r φ a))
          (chartMap (uB D r) r p) =
        partialV (deltaP a) (fun q' => partialV (deltaP a) (fun q => (partialU (deltaP a) φ q - partialU (deltaP a) r q / partialV (deltaP a) r q *
              partialV (deltaP a) φ q) / bondiC D r q) q' /
          partialV (deltaP a) r q') p / partialV (deltaP a) r p ∧
      partialU (bondiImage D r a) (partialV (bondiImage D r a) (bondiW D r φ a))
          (chartMap (uB D r) r p) =
        (partialU (deltaP a) (fun q' => partialV (deltaP a) (fun q => (partialU (deltaP a) φ q - partialU (deltaP a) r q / partialV (deltaP a) r q *
              partialV (deltaP a) φ q) / bondiC D r q) q' /
          partialV (deltaP a) r q') p - partialU (deltaP a) r p / partialV (deltaP a) r p *
            partialV (deltaP a) (fun q' => partialV (deltaP a) (fun q => (partialU (deltaP a) φ q - partialU (deltaP a) r q / partialV (deltaP a) r q *
              partialV (deltaP a) φ q) / bondiC D r q) q' /
          partialV (deltaP a) r q') p) / bondiC D r p ∧
      DifferentiableWithinAt ℝ (fun q' => partialV (deltaP a) (fun q => (partialU (deltaP a) φ q -
          partialU (deltaP a) r q / partialV (deltaP a) r q * partialV (deltaP a) φ q) /
            bondiC D r q) q' / partialV (deltaP a) r q') (deltaP a) p) ∧
    ContinuousOn (partialV (bondiImage D r a) (partialV (bondiImage D r a) (bondiW D r φ a)))
      (chartMap (uB D r) r '' (deltaP a \ centerLine)) ∧
    ContinuousOn (partialU (bondiImage D r a) (partialV (bondiImage D r a) (bondiW D r φ a)))
      (chartMap (uB D r) r '' (deltaP a \ centerLine)) := by
  obtain ⟨hSU, hs, hinj, hΨ, hcd, hcv, hAS⟩ := bondi_ctx hΛ h ha hDp hv
  set S := deltaP a with hS
  set T := deltaP a \ centerLine with hT
  have hTS : T ⊆ S := sdiff_subset
  have hTD : T ⊆ D := hTS.trans hDp
  have hTu : UniqueDiffOn ℝ T := deltaT_uniqueDiffOn ha
  have hsD : IsDoubleNullSolution k Λ D Ω2 r φ := h.2.2.2.2.2.1
  have hk : (1 : WithTop ℕ∞) ≤ k := by exact_mod_cast (show 1 ≤ k by have := hs.1; omega)
  have hφ2 : ContDiffOn ℝ 2 φ S := hs.2.2.2.2.1.of_le (by exact_mod_cast hs.1)
  have hr3 : ContDiffOn ℝ 3 r S :=
    hs.2.2.2.1.of_le (by exact_mod_cast (show 3 ≤ k + 1 by have := hs.1; omega))
  have hφ2D : ContDiffOn ℝ 2 φ D := hsD.2.2.2.2.1.of_le (by exact_mod_cast hsD.1)
  have hQD : ContDiffOn ℝ 1 (partialV D φ) D :=
    DoubleNull.contDiffOn_partialV (n := 1) hφ2D hsD.2.1
  have hQS : ContDiffOn ℝ 1 (partialV S φ) S := DoubleNull.contDiffOn_partialV (n := 1) hφ2 hSU
  have hPS : ContDiffOn ℝ 1 (partialU S φ) S := DoubleNull.contDiffOn_partialU (n := 1) hφ2 hSU
  have hAS2 : ContDiffOn ℝ 2 (partialV S r) S := DoubleNull.contDiffOn_partialV (n := 2) hr3 hSU
  have hUS2 : ContDiffOn ℝ 2 (partialU S r) S := DoubleNull.contDiffOn_partialU (n := 2) hr3 hSU
  have hBS : ContDiffOn ℝ 1 (partialV S (partialV S r)) S :=
    DoubleNull.contDiffOn_partialV (n := 1) hAS2 hSU
  have hVUS : ContDiffOn ℝ 1 (partialV S (partialU S r)) S :=
    DoubleNull.contDiffOn_partialV (n := 1) hUS2 hSU
  have hc1 : ContDiffOn ℝ 1 (bondiC D r) S :=
    ((uB_integrand_contDiffOn h hDp).of_le hk).comp contDiff_fst.contDiffOn
      (fun q hq => fst_mem_Ico hq)
  have hA0 : ∀ q ∈ S, partialV S r q ≠ 0 := fun q hq => (hAS q hq).2.2.ne'
  have hc0 : ∀ q ∈ S, bondiC D r q ≠ 0 := fun q hq => (hcd q hq).2.ne'
  have hd1 : ∀ {f : ℝ × ℝ → ℝ}, ContDiffOn ℝ 1 f S → ∀ q ∈ S, DifferentiableWithinAt ℝ f S q :=
    fun hf q hq => hf.differentiableOn (by norm_num) q hq
  set Gw : ℝ × ℝ → ℝ := fun q => (partialU S φ q - partialU S r q / partialV S r q *
    partialV S φ q) / bondiC D r q with hGwdef
  have hGw : ContDiffOn ℝ 1 Gw S :=
    (hPS.sub (((hUS2.of_le (by norm_num)).div (hAS2.of_le (by norm_num)) hA0).mul hQS)).div
      hc1 hc0
  -- `∂_v G_w` in closed form
  have hpvGw : ∀ q ∈ S, partialV S Gw q =
      (partialU S (partialV S φ) q -
        ((partialV S (partialU S r) q * partialV S r q -
            partialU S r q * partialV S (partialV S r) q) / partialV S r q ^ 2 *
            partialV S φ q +
          partialU S r q / partialV S r q * partialV S (partialV S φ) q)) / bondiC D r q := by
    intro q hq
    have hu := hSU q hq
    have dU := hd1 (hUS2.of_le (by norm_num)) q hq
    have dA := hd1 (hAS2.of_le (by norm_num)) q hq
    have dQ := hd1 hQS q hq
    have dP := hd1 hPS q hq
    have dc := hd1 hc1 q hq
    have hdUA : DifferentiableWithinAt ℝ (fun q => partialU S r q / partialV S r q) S q :=
      dwa_div dU dA (hA0 q hq)
    have hdUAQ : DifferentiableWithinAt ℝ
        (fun q => partialU S r q / partialV S r q * partialV S φ q) S q := hdUA.mul dQ
    have hdN : DifferentiableWithinAt ℝ
        (fun q => partialU S φ q - partialU S r q / partialV S r q * partialV S φ q) S q :=
      dP.sub hdUAQ
    rw [hGwdef, partialV_div' hu (hc0 q hq) hdN dc, (hcv q hq).2,
      DoubleNull.partialV_sub hu dP hdUAQ, DoubleNull.partialV_mul hu hdUA dQ,
      partialV_div' hu (hA0 q hq) dU dA, dn_φ_comm hs hq (deltaP_closure_interior ha hq)]
    have := hc0 q hq
    field_simp
    ring
  set Gw1 : ℝ × ℝ → ℝ := fun q' => partialV S Gw q' / partialV S r q' with hGw1def
  -- `G_w¹` is `C¹` on `Δ_p ∖ Γ`
  have hQeq : EqOn (partialV S φ) (partialV D φ) S := fun q hq =>
    Model2.partialV_subset hDp hSU hq ((hφ2D.differentiableOn (by norm_num)) q (hDp hq))
  have hdQD : ∀ q ∈ S, DifferentiableWithinAt ℝ (partialV D φ) D q := fun q hq =>
    (hQD.differentiableOn (by norm_num)) q (hDp hq)
  have hZT : ContDiffOn ℝ 1 (partialV S (partialV S φ)) T := by
    refine (dv2phi_C1 h ha hDp hf).congr ?_
    intro q hq
    rw [Calc.partialV_congr hQeq (hTS hq), Model2.partialV_subset hDp hSU (hTS hq) (hdQD q (hTS hq))]
  obtain ⟨hN, hNc, -⟩ := Ode.mgW3v_NC1 h hTD (fun q hq => hq.2)
  have hNT : ContDiffOn ℝ 1 (partialU S (partialV S φ)) T := by
    refine hNc.congr ?_
    intro q hq
    rw [Calc.partialU_congr hQeq (hTS hq),
      Model2.partialU_subset hDp hSU (hTS hq) (hdQD q (hTS hq)), hN q hq]
  have hFT : ContDiffOn ℝ 1 (fun q => (partialU S (partialV S φ) q -
        ((partialV S (partialU S r) q * partialV S r q -
            partialU S r q * partialV S (partialV S r) q) / partialV S r q ^ 2 *
            partialV S φ q +
          partialU S r q / partialV S r q * partialV S (partialV S φ) q)) / bondiC D r q /
        partialV S r q) T := by
    have hA : ContDiffOn ℝ 1 (partialV S r) T := (hAS2.of_le (by norm_num)).mono hTS
    have hU : ContDiffOn ℝ 1 (partialU S r) T := (hUS2.of_le (by norm_num)).mono hTS
    have hA0T : ∀ q ∈ T, partialV S r q ≠ 0 := fun q hq => hA0 q (hTS hq)
    exact ((hNT.sub ((((hVUS.mono hTS).mul hA).sub (hU.mul (hBS.mono hTS))).div (hA.pow 2)
      (fun q hq => pow_ne_zero 2 (hA0T q hq)) |>.mul (hQS.mono hTS) |>.add
        ((hU.div hA hA0T).mul hZT))).div (hc1.mono hTS) (fun q hq => hc0 q (hTS hq))).div hA hA0T
  have hG1T : ContDiffOn ℝ 1 Gw1 T :=
    hFT.congr (fun q hq => by simp only [hGw1def, hpvGw q (hTS hq)])
  have hdG1 : ∀ p ∈ T, DifferentiableWithinAt ℝ Gw1 S p := fun p hp =>
    ((hG1T.differentiableOn (by norm_num)) p hp).mono_of_mem_nhdsWithin (deltaT_mem_nhdsWithin hp)
  -- `∂_r w` is the pull-back of `G_w¹`
  have hWG : EqOn (bondiW D r φ a) (bondiPullback D r a Gw) (bondiImage D r a) := by
    rintro _ ⟨p, hp, rfl⟩
    simp only [bondiPullback, left_inv hΛ h ha hDp hv hp, Gw]
    exact val_W hΛ h ha hDp hv hp
  have hEq : EqOn (partialV (bondiImage D r a) (bondiW D r φ a)) (bondiPullback D r a Gw1)
      (bondiImage D r a) := by
    rintro _ ⟨p, hp, rfl⟩
    rw [Calc.partialV_congr hWG (mem_image_of_mem _ hp),
      (pull_at hΛ h ha hDp hv hp (hd1 hGw p hp)).1]
    simp only [bondiPullback, left_inv hΛ h ha hDp hv hp, hGw1def]
    rfl
  have hloc : ∀ p ∈ T,
      DifferentiableWithinAt ℝ (partialV (bondiImage D r a) (bondiW D r φ a))
        (bondiImage D r a) (chartMap (uB D r) r p) ∧
      partialV (bondiImage D r a) (partialV (bondiImage D r a) (bondiW D r φ a))
          (chartMap (uB D r) r p) = partialV S Gw1 p / partialV S r p ∧
      partialU (bondiImage D r a) (partialV (bondiImage D r a) (bondiW D r φ a))
          (chartMap (uB D r) r p) =
        (partialU S Gw1 p - partialU S r p / partialV S r p * partialV S Gw1 p) /
          bondiC D r p := by
    intro p hp
    have hpS : p ∈ S := hTS hp
    have hmem : chartMap (uB D r) r p ∈ bondiImage D r a := mem_image_of_mem _ hpS
    obtain ⟨h1, h2⟩ := pull_at hΛ h ha hDp hv hpS (hdG1 p hp)
    have hmapsΨ : MapsTo (Function.invFunOn (chartMap (uB D r) r) (deltaP a))
        (bondiImage D r a) (deltaP a) :=
      (surjOn_image (chartMap (uB D r) r) (deltaP a)).mapsTo_invFunOn
    have hdS' : DifferentiableWithinAt ℝ Gw1 S
        (Function.invFunOn (chartMap (uB D r) r) (deltaP a) (chartMap (uB D r) r p)) := by
      rw [left_inv hΛ h ha hDp hv hpS]; exact hdG1 p hp
    have hpd : DifferentiableWithinAt ℝ (bondiPullback D r a Gw1) (bondiImage D r a)
        (chartMap (uB D r) r p) := hdS'.comp _ (hΨ _ hmem) hmapsΨ
    refine ⟨hpd.congr (fun y hy => hEq hy) (hEq hmem), ?_, ?_⟩
    · rw [Calc.partialV_congr hEq hmem, h1]
    · rw [Calc.partialU_congr hEq hmem, h2]
  have hdT : ∀ q ∈ T, DifferentiableWithinAt ℝ Gw1 S q := hdG1
  have hcv1 : ContinuousOn (partialV S Gw1) T :=
    ((DoubleNull.contDiffOn_partialV (n := 0) (by simpa using hG1T) hTu).continuousOn).congr
      (fun q hq => (Model2.partialV_subset hTS hTu hq (hdT q hq)).symm)
  have hcu1 : ContinuousOn (partialU S Gw1) T :=
    ((DoubleNull.contDiffOn_partialU (n := 0) (by simpa using hG1T) hTu).continuousOn).congr
      (fun q hq => (Model2.partialU_subset hTS hTu hq (hdT q hq)).symm)
  have hcA : ContinuousOn (partialV S r) T := hAS2.continuousOn.mono hTS
  have hcU : ContinuousOn (partialU S r) T := hUS2.continuousOn.mono hTS
  have hcc : ContinuousOn (bondiC D r) T := hc1.continuousOn.mono hTS
  refine ⟨fun p hp => ⟨(hloc p hp).1, (hloc p hp).2.1, (hloc p hp).2.2, hdG1 p hp⟩, ?_, ?_⟩
  · exact bondi_continuousOn_of_pull_sub hΛ h ha hDp hv hTS
      (hcv1.div hcA (fun q hq => hA0 q (hTS hq))) (fun p hp => (hloc p hp).2.1)
  · exact bondi_continuousOn_of_pull_sub hΛ h ha hDp hv hTS
      ((hcu1.sub ((hcU.div hcA (fun q hq => hA0 q (hTS hq))).mul hcv1)).div hcc
        (fun q hq => hc0 q (hTS hq))) (fun p hp => (hloc p hp).2.2)

end W3v

end CriticalCollapse.Mixed204
