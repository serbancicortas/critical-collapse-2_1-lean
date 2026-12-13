module

public import CriticalCollapse.Proofs.MgEndB.PsiRhs
public import CriticalCollapse.Proofs.MgEndB.CutoffFubini

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgp282 Mgh1290 Mgh1o297

/-- MG-PSIp#gronwall: the full geometric bounds needed on every
actual positive-radius cutoff point, with no smallness premise. -/
theorem psi_cutoff_geometry {k : ℕ} {Λ R a ρ₀ u ε : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ×ℝ)} {Ω r φ : ℝ×ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (ha2 : a ≤ 2*ρ₀) (hu : u ∈ Ico 0 a) (hε : 0 < ε) :
    let δ := 1-Elem.dataMass Λ R d ρ₀
    let U := bondiImage D r a
    let gb := bondiGamBar D r a
    let gam := bondiGam D Ω r a
    ∀ q ∈ cutoffBondi D r a u ε,
      0 < q.2 ∧ q.2 ≤ R ∧ 1 ≤ gb q ∧ 0 ≤ gam q ∧ gam q ≤ 2/δ ∧
        0 ≤ partialV U gb q ∧ partialV U gb q ≤ 2*|Λ| *q.2/δ := by
  intro δ U gb gam q hq
  have ha : 0 < a := hu.1.trans_lt hu.2
  rw [cutoffBondi_eq_image hd hDp hv hu.1 hu.2 hε] at hq
  obtain ⟨p,hp,rfl⟩ := hq
  have hg := mgGeom_noC3 hΛ hρ hm hd ha hDp hv p hp.1 ((mem_deltaP_iff.mp hp.1).2.2.1.trans ha2)
  have hrR : r p ≤ R := by
    have hh := (BpMon4.gt08_radiusFlatBound hd hΛ (hDp hp.1)).2
    have hpm := mem_deltaP_iff.mp hp.1
    linarith only [hh,hpm.1,hpm.2.2.1,ha2,hρ.2]
  exact ⟨hε.trans_le hp.2.2,hrR,hg.2.1.1,by linarith only [hg.2.2.1.1],hg.2.2.1.2,
    hg.2.2.2.1.1,hg.2.2.2.1.2.1.trans_le hg.2.2.2.1.2.2⟩

/-- MG-PSIp#gronwall, MASS-GAP L1156–1157: the actual cutoff RHS
integral is controlled by the two absorbable weighted bulks, the source
square, and a fixed multiple of the cutoff slice density. -/
theorem psi_rhs_cutoff {k : ℕ} {Λ R a ρ₀ u ε σ A : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ×ℝ)} {Ω r φ : ℝ×ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (ha2 : a ≤ 2*ρ₀) (hu : u ∈ Ico 0 a) (hε : ε ∈ Ioc 0 (r (u,a)))
    (hpt : ∀ q ∈ bondiDomain D r 0 a, |q.2*bondiX D r φ a q| ≤ A) :
    let δ := 1-Elem.dataMass Λ R d ρ₀
    let U := bondiImage D r a
    let X := bondiX D r φ a
    let w := bondiW D r φ a
    let gb := bondiGamBar D r a
    let gam := bondiGam D Ω r a
    let ps := psi U w
    let g := partialV U ps
    let G := sourceG U gb X
    let K := cutoffBondi D r a u ε
    let P := fun q:ℝ×ℝ => gb q*g q^2/q.2^(1+σ)
    let Q := fun q:ℝ×ℝ => gb q*ps q^2/q.2^(3+σ)
    let F := fun q:ℝ×ℝ => q.2^(1-σ)*G q^2
    let Sd := fun q:ℝ×ℝ => g q^2*q.2^(-σ)
    let rhs := fun q:ℝ×ℝ => g q*G q/q.2^σ + 3/2*partialV U gb q*g q^2/q.2^σ +
      |Λ| *gam q*q.2^(2-σ)*X q^2*ps q*g q
    (∫ q in K, rhs q) ≤ (1/100:ℝ)*((∫ q in K, P q)+(∫ q in K, Q q)) +
      25*(∫ q in K, F q) +
      (3*|Λ| *R/δ+25*(2*|Λ| *A^2/δ)^2*R^3)*(∫ q in K, Sd q) := by
  intro δ U X w gb gam ps g G K P Q F Sd rhs
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ hm).1
  have hg := psi_cutoff_geometry hΛ hd hρ hm hDp hv ha2 hu hε.1
  obtain ⟨hgb,_,_,_,_,hps,hgC,hGC,hP,_,hRhs,hSd⟩ :=
    cutoff_fields_continuousOn (σ:=σ) hΛ hd hDp hv hf hu.1 hu.2 hε.1
  have hpow (p:ℝ) : ContinuousOn (fun q:ℝ×ℝ => q.2^p) K :=
    continuousOn_snd.rpow_const (fun q hq => Or.inl (hg q hq).1.ne')
  have hQ : ContinuousOn Q K := (hgb.mul (hps.pow 2)).div (hpow (3+σ))
    (fun q hq => (Real.rpow_pos_of_pos (hg q hq).1 _).ne')
  have hF : ContinuousOn F K := (hpow (1-σ)).mul (hGC.pow 2)
  let κ := 3*|Λ| *R/δ+25*(2*|Λ| *A^2/δ)^2*R^3
  have hc := cutoffBondi_isCompact hΛ hd hDp hv hu.1 hu.2 hε.1
  have hiP := hP.integrableOn_compact (μ:=volume) hc
  have hiQ := hQ.integrableOn_compact (μ:=volume) hc
  have hiF := hF.integrableOn_compact (μ:=volume) hc
  have hiS := hSd.integrableOn_compact (μ:=volume) hc
  have hpoint : ∀ q ∈ K, rhs q ≤ (1/100:ℝ)*(P q+Q q)+25*F q+κ*Sd q := by
    intro q hq
    have hgg := hg q hq
    have hqbd : q ∈ bondiDomain D r 0 a := by
      change q ∈ cutoffBondi D r a u ε at hq
      rw [cutoffBondi_eq_image hd hDp hv hu.1 hu.2 hε.1] at hq
      obtain ⟨p,hp,he⟩ := hq
      exact ⟨p,mem_deltaP_iff.mp hp.1,he⟩
    have hh := psi_rhs_bound (ps:=ps q) (gp:=g q) (G:=G q) (σ:=σ) hgg.1 hgg.2.1 (abs_nonneg Λ) hδ hgg.2.2.2.1 hgg.2.2.2.2.1
      hgg.2.2.2.2.2.2 (hpt q hqbd)
    have hp : g q^2/q.2^(1+σ) ≤ P q := by
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hgg.1.le _)
      nlinarith only [hgg.2.2.1,sq_nonneg (g q)]
    have hq' : ps q^2/q.2^(3+σ) ≤ Q q := by
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hgg.1.le _)
      nlinarith only [hgg.2.2.1,sq_nonneg (ps q)]
    dsimp only [rhs,F,Sd,κ]
    dsimp only [P,Q] at hp hq'
    linarith only [hh,hp,hq']
  have hi1 := (hiP.add hiQ).const_mul (1/100:ℝ)
  have hi2 := hiF.const_mul 25
  have hi3 := hiS.const_mul κ
  have hh := setIntegral_mono_on (hRhs.integrableOn_compact (μ:=volume) hc) ((hi1.add hi2).add hi3)
    hc.isClosed.measurableSet hpoint
  have he123 := integral_add (hi1.add hi2) hi3
  have he12 := integral_add hi1 hi2
  have hePQ := integral_add hiP hiQ
  simp only [Pi.add_apply] at he123 he12 hePQ hh
  rw [he123,he12,integral_const_mul,hePQ,integral_const_mul,integral_const_mul] at hh
  exact hh

end CriticalCollapse.MgEndB
