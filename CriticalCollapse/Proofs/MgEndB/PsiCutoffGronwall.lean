module

public import CriticalCollapse.Proofs.MgEndB.PsiScalarInequality
public import CriticalCollapse.Proofs.MgEndB.Gronwall

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgp282 Mgh1290 Mgh1o297

/-- MG-PSIp#gronwall, MASS-GAP L1160–1161: apply Gronwall to the
actual moving cutoff family. The original source constants CG and C4 are
fixed before u; one compact bound works for every earlier time, and the
cutoff error tends to zero. All three uniform cutoff estimates are retained. -/
theorem psi_cutoff_gronwall {k : ℕ} {Λ R a ρ₀ A At E S : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ×ℝ)} {Ω r φ : ℝ×ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (ha2 : a ≤ 2*ρ₀)
    (hA : 0 ≤ A) (hAt : 0 ≤ At) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hpt : ∀ q ∈ bondiDomain D r 0 a, |q.2*bondiX D r φ a q| ≤ A)
    (hptw : ∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
      |bondiX D r φ a q| ≤ (A+At)*q.2^(-1+(1/100:ℝ)/2))
    (hens : ∀ t ∈ Ico 0 a,
      (∫ y in (0:ℝ)..r (t,a), y*partialV (bondiImage D r a) (bondiW D r φ a) (uB D r t,y)^2) ≤ E^2 ∧
      (∫ y in (0:ℝ)..r (t,a),
        (bondiW D r φ a (uB D r t,y)-bondiGamBar D r a (uB D r t,y)*bondiX D r φ a (uB D r t,y))^2/y) ≤ E^2 ∧
      (∫ y in (0:ℝ)..r (t,a), y*partialV (bondiImage D r a) (bondiX D r φ a) (uB D r t,y)^2) ≤ S) :
    let σ : ℝ := 1/100
    let δ := 1-Elem.dataMass Λ R d ρ₀
    let c4 := |Λ| * (4*(A+At)/(δ*Real.sqrt σ))*E/2
    let CG := psiSourceConstant Λ δ σ A At E S (uB D r a) R+240*c4^2*R^5*uB D r a*E^2
    let C4 := 3*|Λ| *R/δ+25*(2*|Λ| *A^2/δ)^2*R^3+|Λ| /δ*(2/σ)^2*R+1500*c4^2*R^(5+σ)
    ∀ u ∈ Ico 0 a, ∃ M : ℝ, 0 ≤ M ∧
      (∀ q ∈ truncBondi D r a u, |partialV (bondiImage D r a) (bondiW D r φ a) q| ≤ M) ∧
      let e := fun ε:ℝ => (1/2:ℝ)*(1+|Λ| *R^2/δ)*a*ε^(1-σ)*M^2+
        |Λ| /δ*(2/σ)*M^2*ε^(3-σ)*a
      Tendsto e (𝓝[>] 0) (𝓝 0) ∧
      ∀ ε ∈ Ioc 0 (r (u,a)),
        (psiSlice D r φ a σ ε u+psiCutoffBulk D r φ a σ ε u/12 ≤
          psiSlice D r φ a σ 0 0+25*CG+e ε+C4*(∫ s in (0:ℝ)..uB D r u,
            psiSlice D r φ a σ ε (Function.invFunOn (uB D r) (Icc 0 a) s))) ∧
        psiSlice D r φ a σ ε u ≤ (psiSlice D r φ a σ 0 0+25*CG+e ε)*Real.exp (C4*uB D r u) ∧
        psiCutoffBulk D r φ a σ ε u ≤ 12*(psiSlice D r φ a σ 0 0+25*CG+e ε)*Real.exp (C4*uB D r u) ∧
        psiSlice D r φ a σ ε u+psiCutoffBulk D r φ a σ ε u ≤
          13*(psiSlice D r φ a σ 0 0+25*CG+e ε)*Real.exp (C4*uB D r u) := by
  intro σ δ c4 CG C4 u hu
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ hm).1
  have hR0 : 0 ≤ R := hd.1.le
  have hC4 : 0 ≤ C4 := by dsimp only [C4]; positivity
  obtain ⟨M,hM,hMb,_,_⟩ := mgPsiPCutoffIdentity_dev hΛ hd hf hρ hm hDp hv ha ha2 hu
    (σ:=σ) (by norm_num [σ]) (by norm_num [σ]) rfl
  refine ⟨M,hM,hMb,psi_cutoff_error_tendsto Λ R δ a M,?_⟩
  intro ε hε
  let T := Function.invFunOn (uB D r) (Icc 0 a)
  let su := uB D r u
  let Sf := fun s => psiSlice D r φ a σ ε (T s)
  let Bf := fun s => psiCutoffBulk D r φ a σ ε (T s)
  let I := psiSlice D r φ a σ 0 0
  let e := (1/2:ℝ)*(1+|Λ| *R^2/δ)*a*ε^(1-σ)*M^2+|Λ| /δ*(2/σ)*M^2*ε^(3-σ)*a
  have hc := psi_cutoff_coordinates hΛ hd hρ hm hDp hv ha2 hu hε
  have hsu : 0 ≤ su := by
    have hh := (uB_strictMono hd hDp hΛ ha.le).monotoneOn ⟨le_rfl,ha.le⟩ ⟨hu.1,hu.2.le⟩ hu.1
    simpa only [su,uB,intervalIntegral.integral_same] using hh
  have hTI : ∀ s ∈ Icc 0 su, T s ∈ Ico 0 a :=
    fun s hs => ⟨(hc.1 s hs).1.1,(hc.1 s hs).1.2.trans_lt hu.2⟩
  have hMrestrict : ∀ s ∈ Icc 0 su, ∀ q ∈ truncBondi D r a (T s),
      |partialV (bondiImage D r a) (bondiW D r φ a) q| ≤ M := by
    intro s hs q hq
    obtain ⟨p,hp,he⟩ := hq
    exact hMb q ⟨p,⟨hp.1,hp.2.trans (hc.1 s hs).1.2⟩,he⟩
  have hS0 : ∀ s ∈ Icc 0 su, 0 ≤ Sf s := by
    intro s hs
    apply intervalIntegral.integral_nonneg (hc.2.2.1 s hs).1
    intro y hy
    exact mul_nonneg (Real.rpow_nonneg (hε.1.le.trans hy.1) _) (sq_nonneg _)
  have hB0 : ∀ s ∈ Icc 0 su, 0 ≤ Bf s := by
    intro s hs
    have ht := hTI s hs
    have hK := cutoffBondi_isCompact hΛ hd hDp hv ht.1 ht.2 hε.1
    exact setIntegral_nonneg hK.isClosed.measurableSet (fun q hq =>
      psiBulkDensity_nonneg D r φ a σ (hε.1.le.trans hq.choose_spec.2.2.1))
  have hcont : ContinuousOn Sf (Icc 0 su) := psi_slice_continuous hΛ hd hf hρ hm hDp hv ha2 hu hε
  have henergy : ∀ s ∈ Icc 0 su, Sf s+Bf s/12 ≤ I+25*CG+e+∫ z in (0:ℝ)..s, C4*Sf z := by
    intro s hs
    have hh := psi_scalar_inequality hΛ hd hf hρ hm ha hDp hv ha2 (hTI s hs)
      ⟨hε.1,(hc.2.2.1 s hs).1⟩ hA hAt hE hS hpt hptw hens (hMrestrict s hs)
    dsimp only at hh
    rw [(hc.1 s hs).2] at hh
    rw [intervalIntegral.integral_const_mul]
    exact hh
  have hg := psi_gronwall_energy hsu hC4 hcont hS0 hB0 henergy su ⟨hsu,le_rfl⟩
  have hTsu : T su = u := (uB_strictMono hd hDp hΛ ha.le).injOn.leftInvOn_invFunOn ⟨hu.1,hu.2.le⟩
  have hh := henergy su ⟨hsu,le_rfl⟩
  rw [intervalIntegral.integral_const_mul] at hh
  simpa only [Sf,Bf,hTsu,I,e] using And.intro hh hg

end CriticalCollapse.MgEndB
