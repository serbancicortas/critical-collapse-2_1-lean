module

public import CriticalCollapse.Proofs.MgEndB.PsiRhsCutoff
public import CriticalCollapse.Proofs.MgEndB.PsiAssembly

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgp282 Mgh1290 Mgh1o297

/-- MG-PSIp#gronwall, MASS-GAP L1153: the inner Psi boundary
density is exactly the vanishing radial power times the second derivative. -/
theorem psi_boundary_power {U : Set (ℝ×ℝ)} {w : ℝ×ℝ → ℝ} {s b σ : ℝ}
    (hb : 0 < b) :
    psi U w (s,b)^2/b^(2+σ) = b^(1-σ)*partialV U w (s,b)^2 := by
  dsimp only [psi]
  rw [mul_pow,← Real.rpow_mul_natCast hb.le]
  have hp : b^((3/2:ℝ)*2)/b^(2+σ) = b^(1-σ) := by
    rw [← Real.rpow_sub hb]
    congr 1; ring
  calc
    _ = (b^((3/2:ℝ)*2)/b^(2+σ))*partialV U w (s,b)^2 := by ring
    _ = _ := by rw [hp]

/-- MG-PSIp#gronwall, MASS-GAP L1153: the actual Hardy lower
boundary is bounded by the literal source o(1), for any chosen bound on
the compact truncation. This bound can therefore be shared by earlier times. -/
theorem psi_boundary_error {k : ℕ} {Λ R a ρ₀ u ε M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ×ℝ)} {Ω r φ : ℝ×ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (ha2 : a ≤ 2*ρ₀) (hu : u ∈ Ico 0 a) (hε : ε ∈ Ioc 0 (r (u,a)))
    (hM : ∀ q ∈ truncBondi D r a u,
      |partialV (bondiImage D r a) (bondiW D r φ a) q| ≤ M) :
    let σ : ℝ := 1/100
    let δ := 1-Elem.dataMass Λ R d ρ₀
    let U := bondiImage D r a
    let gb := bondiGamBar D r a
    let ps := psi U (bondiW D r φ a)
    (50/101:ℝ)*(∫ s in (0:ℝ)..uB D r u, gb (s,ε)*ps (s,ε)^2/ε^(2+σ)) ≤
      (1/2:ℝ)*(1+|Λ| *R^2/δ)*a*ε^(1-σ)*M^2 := by
  intro σ δ U gb ps
  let K := cutoffBondi D r a u ε
  let C := (1/2:ℝ)*(1+|Λ| *R^2/δ)*ε^(1-σ)*M^2
  have hε0 : 0 < ε := hε.1
  have hR0 : 0 ≤ R := hd.1.le
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ hm).1
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hc := psi_cutoff_coordinates hΛ hd hρ hm hDp hv ha2 hu hε
  have hg := psi_cutoff_geometry hΛ hd hρ hm hDp hv ha2 hu hε.1
  have hsu : 0 ≤ uB D r u := by
    have hh := (uB_strictMono hd hDp hΛ ha.le).monotoneOn
      ⟨le_rfl,ha.le⟩ ⟨hu.1,hu.2.le⟩ hu.1
    simpa only [uB,intervalIntegral.integral_same] using hh
  have hmap : MapsTo (fun s:ℝ => (s,ε)) (Icc 0 (uB D r u)) K := by
    intro s hs
    change (s,ε) ∈ cutoffBondi D r a u ε
    rw [hc.2.2.2]
    exact ⟨hs,⟨le_rfl,(hc.2.2.1 s hs).1⟩⟩
  obtain ⟨hgb,_,_,_,_,hps,_,_,_,_,_,_⟩ :=
    cutoff_fields_continuousOn (σ:=σ) hΛ hd hDp hv hf hu.1 hu.2 hε.1
  have hi := (((hgb.mul (hps.pow 2)).div_const (ε^(2+σ))).comp
    (continuousOn_id.prodMk continuousOn_const) hmap).intervalIntegrable_of_Icc (μ:=volume) hsu
  have hpoint : ∀ s ∈ Icc 0 (uB D r u),
      (50/101:ℝ)*(gb (s,ε)*ps (s,ε)^2/ε^(2+σ)) ≤ C := by
    intro s hs
    have hq := hmap hs
    have hM' := hM (s,ε) (cutoffBondi_subset_truncBondi hd hDp hv hu.1 hu.2 hε.1 hq)
    have hM2 : partialV U (bondiW D r φ a) (s,ε)^2 ≤ M^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hM' 2
    have hgbU : gb (s,ε) ≤ 1+|Λ| *R^2/δ := by
      change (s,ε) ∈ cutoffBondi D r a u ε at hq
      rw [cutoffBondi_eq_image hd hDp hv hu.1 hu.2 hε.1] at hq
      obtain ⟨p,hp,he⟩ := hq
      have hh := mgGeom_noC3 hΛ hρ hm hd ha hDp hv p hp.1 ((mem_deltaP_iff.mp hp.1).2.2.1.trans ha2)
      rw [he] at hh
      have hεR := (hg (s,ε) (hmap hs)).2.1
      exact hh.2.1.2.trans (by gcongr)
    rw [mul_div_assoc,psi_boundary_power hε.1]
    dsimp only [C]
    have hgb0 : 0 ≤ gb (s,ε) := by linarith only [(hg (s,ε) (hmap hs)).2.2.1]
    have hcoef : (50/101:ℝ)*gb (s,ε) ≤ (1/2:ℝ)*(1+|Λ| *R^2/δ) := by
      nlinarith only [hgbU,hgb0]
    calc
      _ = ((50/101:ℝ)*gb (s,ε))*ε^(1-σ)*partialV U (bondiW D r φ a) (s,ε)^2 := by ring
      _ ≤ ((1/2:ℝ)*(1+|Λ| *R^2/δ))*ε^(1-σ)*M^2 := by gcongr
  have hh := intervalIntegral.integral_mono_on hsu (hi.const_mul (50/101:ℝ)) intervalIntegrable_const hpoint
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const] at hh
  simp only [sub_zero,smul_eq_mul] at hh
  have ht := (bondi_time_le_model hΛ hd ha hDp hv hu).trans hu.2.le
  have hCt := mul_le_mul_of_nonneg_right ht (show 0 ≤ C by dsimp only [C]; positivity)
  dsimp only [C] at hh hCt
  dsimp only [U,gb,ps,Function.comp_apply,Pi.mul_apply,Pi.pow_apply,id_eq] at hh ⊢
  simpa only [mul_assoc,mul_comm,mul_left_comm] using hh.trans hCt

end CriticalCollapse.MgEndB
