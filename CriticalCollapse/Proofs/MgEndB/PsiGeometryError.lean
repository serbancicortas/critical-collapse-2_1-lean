module

public import CriticalCollapse.Proofs.MgEndB.PsiRhsCutoff
public import CriticalCollapse.Proofs.MgEndB.PsiHardySlice
public import CriticalCollapse.Proofs.MgEndB.PsiSliceContinuity

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgp282 Mgh1290 Mgh1o297

/-- MG-PSIp#gronwall, MASS-GAP L1156: integrate the actual geometric
Psi error. Its non-slice contribution is the explicit vanishing cutoff
power times the compact second-derivative bound; no radius smallness is used. -/
theorem psi_geometric_error {k : ℕ} {Λ R a ρ₀ u ε σ M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ×ℝ)} {Ω r φ : ℝ×ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (ha2 : a ≤ 2*ρ₀) (hu : u ∈ Ico 0 a) (hε : ε ∈ Ioc 0 (r (u,a))) (hσ : 0 < σ)
    (hM : ∀ q ∈ truncBondi D r a u,
      |partialV (bondiImage D r a) (bondiW D r φ a) q| ≤ M) :
    let δ := 1-Elem.dataMass Λ R d ρ₀
    let U := bondiImage D r a
    let gb := bondiGamBar D r a
    let ps := psi U (bondiW D r φ a)
    let K := cutoffBondi D r a u ε
    let T := Function.invFunOn (uB D r) (Icc 0 a)
    (∫ q in K, partialV U gb q*ps q^2/q.2^(2+σ)) ≤
      (2*|Λ| /δ)*((2/σ)^2*R*(∫ s in (0:ℝ)..uB D r u, psiSlice D r φ a σ ε (T s)) +
        (2/σ)*M^2*ε^(3-σ)*uB D r u) := by
  intro δ U gb ps K T
  let H := fun q:ℝ×ℝ => ps q^2/q.2^(1+σ)
  let F := fun q:ℝ×ℝ => partialV U gb q*ps q^2/q.2^(2+σ)
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ hm).1
  have hsu : 0 ≤ uB D r u := by
    have hh := (uB_strictMono hd hDp hΛ ha.le).monotoneOn
      ⟨le_rfl,ha.le⟩ ⟨hu.1,hu.2.le⟩ hu.1
    simpa only [uB,intervalIntegral.integral_same] using hh
  have hgeo := psi_cutoff_geometry hΛ hd hρ hm hDp hv ha2 hu hε.1
  have hc := psi_cutoff_coordinates hΛ hd hρ hm hDp hv ha2 hu hε
  obtain ⟨_,_,hgbr,_,_,hps,_,_,_,_,_,_⟩ :=
    cutoff_fields_continuousOn (σ:=σ) hΛ hd hDp hv hf hu.1 hu.2 hε.1
  have hpow (p:ℝ) : ContinuousOn (fun q:ℝ×ℝ => q.2^p) K :=
    continuousOn_snd.rpow_const (fun q hq => Or.inl (hgeo q hq).1.ne')
  have hH : ContinuousOn H K := (hps.pow 2).div (hpow (1+σ))
    (fun q hq => (Real.rpow_pos_of_pos (hgeo q hq).1 _).ne')
  have hF : ContinuousOn F K := (hgbr.mul (hps.pow 2)).div (hpow (2+σ))
    (fun q hq => (Real.rpow_pos_of_pos (hgeo q hq).1 _).ne')
  have hK := cutoffBondi_isCompact hΛ hd hDp hv hu.1 hu.2 hε.1
  have hpoint : ∀ q ∈ K, F q ≤ (2*|Λ| /δ)*H q := by
    intro q hq
    have hg := hgeo q hq
    have hh := mul_le_mul_of_nonneg_right hg.2.2.2.2.2.2
      (div_nonneg (sq_nonneg (ps q)) (Real.rpow_nonneg hg.1.le (2+σ)))
    have hp : q.2^(2+σ) = q.2*q.2^(1+σ) := by
      conv_rhs => arg 1; rw [← Real.rpow_one q.2]
      rw [← Real.rpow_add hg.1]
      congr 1; ring
    dsimp only [F,H]
    convert hh using 1
    · ring
    · rw [hp]
      dsimp only [δ]
      field_simp [hg.1.ne']
  have hh := setIntegral_mono_on (hF.integrableOn_compact (μ:=volume) hK)
    ((hH.integrableOn_compact (μ:=volume) hK).const_mul (2*|Λ| /δ)) hK.isClosed.measurableSet hpoint
  rw [integral_const_mul] at hh
  have hH' : ContinuousOn H {q | q.1 ∈ Icc 0 (uB D r u) ∧ q.2 ∈ Icc ε (r (T q.1,a))} := by
    have hHcopy := hH
    change ContinuousOn H (cutoffBondi D r a u ε) at hHcopy
    rwa [hc.2.2.2] at hHcopy
  have hHi := (moving_slice_continuous hc.2.1 (fun s hs => (hc.2.2.1 s hs).1) hH').intervalIntegrable_of_Icc
    (μ:=volume) hsu
  have hSi := (psi_slice_continuous (σ:=σ) hΛ hd hf hρ hm hDp hv ha2 hu hε).intervalIntegrable_of_Icc
    (μ:=volume) hsu
  have hslice : ∀ s ∈ Icc 0 (uB D r u),
      (∫ y in ε..r (T s,a), H (s,y)) ≤ (2/σ)^2*R*psiSlice D r φ a σ ε (T s)+
        (2/σ)*M^2*ε^(3-σ) := by
    intro s hs
    have ht : T s ∈ Ico 0 a := ⟨(hc.1 s hs).1.1,(hc.1 s hs).1.2.trans_lt hu.2⟩
    have hpt : (s,ε) ∈ K := by
      change (s,ε) ∈ cutoffBondi D r a u ε
      rw [hc.2.2.2]
      exact ⟨hs,⟨le_rfl,(hc.2.2.1 s hs).1⟩⟩
    have hMb := hM (s,ε) (cutoffBondi_subset_truncBondi hd hDp hv hu.1 hu.2 hε.1 hpt)
    rw [← (hc.1 s hs).2] at hMb
    have hr := psi_hardy_slice hΛ hd hf ha hDp hv ht ⟨hε.1,(hc.2.2.1 s hs).1⟩ (hc.2.2.1 s hs).2 hσ hMb
    rw [(hc.1 s hs).2] at hr
    exact hr
  have hsum := intervalIntegral.integral_mono_on hsu hHi
    ((hSi.const_mul ((2/σ)^2*R)).add intervalIntegrable_const) hslice
  rw [intervalIntegral.integral_add (hSi.const_mul ((2/σ)^2*R)) intervalIntegrable_const,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at hsum
  simp only [sub_zero,smul_eq_mul] at hsum
  rw [psi_cutoff_set_integral hΛ hd hρ hm hDp hv ha2 hu hε hH] at hh
  exact hh.trans (by convert mul_le_mul_of_nonneg_left hsum (show 0 ≤ 2*|Λ| /δ by positivity) using 1 <;> ring)

end CriticalCollapse.MgEndB
