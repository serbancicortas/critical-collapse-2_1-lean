module

public import CriticalCollapse.Proofs.MgEndB.PsiGeometryError
public import CriticalCollapse.Proofs.MgEndB.PsiBoundary

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgp282 Mgh1290 Mgh1o297

/-- MG-PSIp#gronwall: scalar absorption of the two one-hundredth
bulk terms leaves the literal one-twelfth coefficient. -/
theorem psi_bulk_absorb {s flux P Q B I gm bd rhs src J k1 k2 eBd eHs eHa : ℝ}
    (hf : 0 ≤ flux) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hB : B ≤ P+Q)
    (he : s+flux+(1/9:ℝ)*P+(1/8:ℝ)*Q ≤ I+(50/101:ℝ)*gm+bd+rhs)
    (hr : rhs ≤ (1/100:ℝ)*(P+Q)+25*src+k1*J)
    (hg : (50/101:ℝ)*gm ≤ k2*J+eHs) (hb : bd ≤ eBd) (ht : eHs ≤ eHa) :
    s+B/12 ≤ I+eBd+eHa+25*src+(k1+k2)*J := by
  nlinarith only [hf,hP,hQ,hB,he,hr,hg,hb,ht]

/-- MG-PSIp#gronwall, MASS-GAP L1155–1160: the actual cutoff
identity, source Young terms, geometric Hardy error and inner boundary
combine into the source one-twelfth bulk inequality. The source square is
kept explicit here, to be replaced by the sharp consumer bound. -/
theorem psi_cutoff_energy {k : ℕ} {Λ R a ρ₀ u ε A M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ×ℝ)} {Ω r φ : ℝ×ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (ha2 : a ≤ 2*ρ₀) (hu : u ∈ Ico 0 a) (hε : ε ∈ Ioc 0 (r (u,a)))
    (hpt : ∀ q ∈ bondiDomain D r 0 a, |q.2*bondiX D r φ a q| ≤ A)
    (hM : ∀ q ∈ truncBondi D r a u,
      |partialV (bondiImage D r a) (bondiW D r φ a) q| ≤ M) :
    let σ : ℝ := 1/100
    let δ := 1-Elem.dataMass Λ R d ρ₀
    let U := bondiImage D r a
    let w := bondiW D r φ a
    let X := bondiX D r φ a
    let gb := bondiGamBar D r a
    let G := sourceG U gb X
    let T := Function.invFunOn (uB D r) (Icc 0 a)
    let κ := 3*|Λ| *R/δ+25*(2*|Λ| *A^2/δ)^2*R^3+|Λ| /δ*(2/σ)^2*R
    let e := (1/2:ℝ)*(1+|Λ| *R^2/δ)*a*ε^(1-σ)*M^2 +
      |Λ| /δ*(2/σ)*M^2*ε^(3-σ)*a
    psiSlice D r φ a σ ε u + psiCutoffBulk D r φ a σ ε u/12 ≤
      psiSlice D r φ a σ ε 0 + e +
      25*(∫ s in (0:ℝ)..uB D r u, ∫ y in ε..r (T s,a), y^(1-σ)*G (s,y)^2) +
      κ*(∫ s in (0:ℝ)..uB D r u, psiSlice D r φ a σ ε (T s)) := by
  intro σ δ U w X gb G T κ e
  have ha : 0 < a := hu.1.trans_lt hu.2
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ hm).1
  let K := cutoffBondi D r a u ε
  let ps := psi U w
  let g := partialV U ps
  let P := fun q:ℝ×ℝ => gb q*g q^2/q.2^(1+σ)
  let Q := fun q:ℝ×ℝ => gb q*ps q^2/q.2^(3+σ)
  let F := fun q:ℝ×ℝ => q.2^(1-σ)*G q^2
  let Sd := fun q:ℝ×ℝ => g q^2*q.2^(-σ)
  let Gm := fun q:ℝ×ℝ => partialV U gb q*ps q^2/q.2^(2+σ)
  let rhs := fun q:ℝ×ℝ => g q*G q/q.2^σ+3/2*partialV U gb q*g q^2/q.2^σ+
    |Λ| *bondiGam D Ω r a q*q.2^(2-σ)*X q^2*ps q*g q
  have hgeo := psi_cutoff_geometry hΛ hd hρ hm hDp hv ha2 hu hε.1
  have hc := psi_cutoff_coordinates hΛ hd hρ hm hDp hv ha2 hu hε
  have hK := cutoffBondi_isCompact hΛ hd hDp hv hu.1 hu.2 hε.1
  obtain ⟨hgb,_,hgbr,_,_,hps,hg,hG,hP,_,hrhs,hSd⟩ :=
    cutoff_fields_continuousOn (σ:=σ) hΛ hd hDp hv hf hu.1 hu.2 hε.1
  have hpow (p:ℝ) : ContinuousOn (fun q:ℝ×ℝ => q.2^p) K :=
    continuousOn_snd.rpow_const (fun q hq => Or.inl (hgeo q hq).1.ne')
  have hQ : ContinuousOn Q K := (hgb.mul (hps.pow 2)).div (hpow (3+σ))
    (fun q hq => (Real.rpow_pos_of_pos (hgeo q hq).1 _).ne')
  have hF : ContinuousOn F K := (hpow (1-σ)).mul (hG.pow 2)
  have hGm : ContinuousOn Gm K := (hgbr.mul (hps.pow 2)).div (hpow (2+σ))
    (fun q hq => (Real.rpow_pos_of_pos (hgeo q hq).1 _).ne')
  have hP0 : 0 ≤ ∫ q in K, P q := setIntegral_nonneg hK.isClosed.measurableSet
    (fun q hq => div_nonneg (mul_nonneg (by linarith only [(hgeo q hq).2.2.1]) (sq_nonneg _))
      (Real.rpow_nonneg (hgeo q hq).1.le _))
  have hQ0 : 0 ≤ ∫ q in K, Q q := setIntegral_nonneg hK.isClosed.measurableSet
    (fun q hq => div_nonneg (mul_nonneg (by linarith only [(hgeo q hq).2.2.1]) (sq_nonneg _))
      (Real.rpow_nonneg (hgeo q hq).1.le _))
  have hGm0 : 0 ≤ ∫ q in K, Gm q := setIntegral_nonneg hK.isClosed.measurableSet
    (fun q hq => div_nonneg (mul_nonneg (hgeo q hq).2.2.2.2.2.1 (sq_nonneg _))
      (Real.rpow_nonneg (hgeo q hq).1.le _))
  have hbulkC : ContinuousOn (psiBulkDensity D r φ a σ) K := by
    exact ((hg.pow 2).div (hpow (1+σ)) (fun q hq => (Real.rpow_pos_of_pos (hgeo q hq).1 _).ne')).add
      ((hps.pow 2).div (hpow (3+σ)) (fun q hq => (Real.rpow_pos_of_pos (hgeo q hq).1 _).ne'))
  have hbulk : psiCutoffBulk D r φ a σ ε u ≤ (∫ q in K, P q)+(∫ q in K, Q q) := by
    have hh := setIntegral_mono_on (hbulkC.integrableOn_compact (μ:=volume) hK)
      ((hP.integrableOn_compact (μ:=volume) hK).add (hQ.integrableOn_compact (μ:=volume) hK))
      hK.isClosed.measurableSet (fun q hq => ?_)
    swap
    · dsimp only [psiBulkDensity,P,Q]
      have hp : g q^2/q.2^(1+σ) ≤ gb q*g q^2/q.2^(1+σ) := by
        apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (hgeo q hq).1.le _)
        nlinarith only [(hgeo q hq).2.2.1,sq_nonneg (g q)]
      have hq' : ps q^2/q.2^(3+σ) ≤ gb q*ps q^2/q.2^(3+σ) := by
        apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (hgeo q hq).1.le _)
        nlinarith only [(hgeo q hq).2.2.1,sq_nonneg (ps q)]
      exact add_le_add hp hq'
    have he := integral_add (hP.integrableOn_compact (μ:=volume) hK) (hQ.integrableOn_compact (μ:=volume) hK)
    simp only [Pi.add_apply] at he hh
    rw [he] at hh
    exact hh
  have hSdEq : (∫ q in K, Sd q) = ∫ s in (0:ℝ)..uB D r u, psiSlice D r φ a σ ε (T s) := by
    rw [psi_cutoff_set_integral hΛ hd hρ hm hDp hv ha2 hu hε hSd]
    apply intervalIntegral.integral_congr
    intro s hs
    have hsu : 0 ≤ uB D r u := by
      have hh := (uB_strictMono hd hDp hΛ ha.le).monotoneOn ⟨le_rfl,ha.le⟩ ⟨hu.1,hu.2.le⟩ hu.1
      simpa only [uB,intervalIntegral.integral_same] using hh
    rw [uIcc_of_le hsu] at hs
    dsimp only [psiSlice,Sd]
    rw [(hc.1 s hs).2]
    apply intervalIntegral.integral_congr
    intro y hy
    dsimp only
    ring
  have hRhs := psi_rhs_cutoff (σ:=σ) hΛ hd hf hρ hm hDp hv ha2 hu hε hpt
  dsimp only at hRhs
  dsimp only [K,Sd,g,ps,U,w,T] at hSdEq
  rw [hSdEq] at hRhs
  have hGeom := psi_geometric_error (σ:=σ) hΛ hd hf hρ hm hDp hv ha2 hu hε (by norm_num [σ]) hM
  have hBd := psi_boundary_error hΛ hd hf hρ hm hDp hv ha2 hu hε hM
  have ht := (bondi_time_le_model hΛ hd ha hDp hv hu).trans hu.2.le
  have hε0 : 0 < ε := hε.1
  have hHardyTime := mul_le_mul_of_nonneg_right ht
    (show 0 ≤ |Λ| /δ*(2/σ)*M^2*ε^(3-σ) by dsimp only [σ]; positivity)
  obtain ⟨_,_,_,hcuts,_⟩ := mgPsiPCutoffIdentity_dev hΛ hd hf hρ hm hDp hv ha ha2 hu
    (σ:=σ) (by norm_num [σ]) (by norm_num [σ]) rfl
  obtain ⟨_,_,_,_,hflux,_,_,_,hen,_⟩ := hcuts ε hε
  rw [← psi_cutoff_set_integral hΛ hd hρ hm hDp hv ha2 hu hε hP,
    ← psi_cutoff_set_integral hΛ hd hρ hm hDp hv ha2 hu hε hQ,
    ← psi_cutoff_set_integral hΛ hd hρ hm hDp hv ha2 hu hε hGm,
    ← psi_cutoff_set_integral hΛ hd hρ hm hDp hv ha2 hu hε hrhs] at hen
  have hslice : (∫ y in ε..r (u,a), g (uB D r u,y)^2*y^(-σ)) = psiSlice D r φ a σ ε u := by
    apply intervalIntegral.integral_congr
    intro y hy
    dsimp only [psiSlice,g,ps]
    ring
  have hinit : (∫ y in ε..r (0,a), g (0,y)^2*y^(-σ)) = psiSlice D r φ a σ ε 0 := by
    dsimp only [psiSlice]
    rw [show uB D r 0 = 0 by simp [uB]]
    apply intervalIntegral.integral_congr
    intro y hy
    dsimp only [g,ps]
    ring
  rw [hslice,hinit] at hen
  let JP := ∫ q in K, P q
  let JQ := ∫ q in K, Q q
  let JGm := ∫ q in K, Gm q
  let Jsrc := ∫ q in K, F q
  let JR := ∫ q in K, rhs q
  let J := ∫ s in (0:ℝ)..uB D r u, psiSlice D r φ a σ ε (T s)
  let Bd := (50/101:ℝ)*(∫ s in (0:ℝ)..uB D r u, gb (s,ε)*ps (s,ε)^2/ε^(2+σ))
  let flux := (1/2:ℝ)*(∫ s in (0:ℝ)..uB D r u, gb (s,ε)*ε^(-σ)*g (s,ε)^2)
  let k1 := 3*|Λ| *R/δ+25*(2*|Λ| *A^2/δ)^2*R^3
  let k2 := |Λ| /δ*(2/σ)^2*R
  let eBd := (1/2:ℝ)*(1+|Λ| *R^2/δ)*a*ε^(1-σ)*M^2
  let eHs := |Λ| /δ*(2/σ)*M^2*ε^(3-σ)*uB D r u
  let eHa := |Λ| /δ*(2/σ)*M^2*ε^(3-σ)*a
  change 0 ≤ JP at hP0
  change 0 ≤ JQ at hQ0
  change 0 ≤ JGm at hGm0
  change psiCutoffBulk D r φ a σ ε u ≤ JP+JQ at hbulk
  change JR ≤ (1/100:ℝ)*(JP+JQ)+25*Jsrc+k1*J at hRhs
  change Bd ≤ eBd at hBd
  have hHardyTime' : eHs ≤ eHa := by
    convert hHardyTime using 1 <;> dsimp only [eHs,eHa] <;> ring
  have hcval : (7+3*σ)/(8*(1+σ))-(3/8:ℝ) = (50/101:ℝ) := by norm_num [σ]
  rw [hcval] at hen
  change psiSlice D r φ a σ ε u+flux+(1/9:ℝ)*JP+(1/8:ℝ)*JQ ≤
    psiSlice D r φ a σ ε 0+(50/101:ℝ)*JGm+Bd+JR at hen
  change 0 ≤ flux at hflux
  have hGeomHalf : (1/2:ℝ)*JGm ≤ k2*J+eHs := by
    have hh := mul_le_mul_of_nonneg_left hGeom (show (0:ℝ) ≤ 1/2 by norm_num)
    convert hh using 1
    dsimp only [k2,J,eHs]
    ring
  have hGmHalf : (50/101:ℝ)*JGm ≤ (1/2:ℝ)*JGm := by linarith only [hGm0]
  have hclosed := psi_bulk_absorb hflux hP0 hQ0 hbulk hen hRhs
    (hGmHalf.trans hGeomHalf) hBd hHardyTime'
  rw [← psi_cutoff_set_integral hΛ hd hρ hm hDp hv ha2 hu hε hF]
  convert hclosed using 1
  dsimp only [e,κ,k1,k2,eBd,eHa,Jsrc,J]
  ring

end CriticalCollapse.MgEndB
