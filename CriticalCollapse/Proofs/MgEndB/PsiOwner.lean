module

public import CriticalCollapse.Proofs.MgEndB.PsiCutoffGronwall
public import CriticalCollapse.Proofs.MgEndB.PsiExhaustionActual
public import CriticalCollapse.Proofs.MgEndB.PsiPointwise

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgp282 Mgh1290 Mgh1o297

/-- MG-PSIp#gronwall, MASS-GAP L1162: actual uncut integrability,
global energy and both limits, at constants fixed before u. All cutoff
bounds, the small error and the monotone exhaustions are discharged. -/
theorem psi_uncut_estimates {k : ℕ} {Λ R a ρ₀ A At E S : ℝ} {d : ℝ → ℝ}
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
    let I := psiSlice D r φ a σ 0 0
    ∀ u ∈ Ico 0 a,
      IntervalIntegrable (fun y => y^(-σ)*partialV (bondiImage D r a)
        (psi (bondiImage D r a) (bondiW D r φ a)) (uB D r u,y)^2) volume 0 (r (u,a)) ∧
      IntegrableOn (psiBulkDensity D r φ a σ) (truncBondi D r a u) volume ∧
      psiSlice D r φ a σ 0 u+psiBulk D r φ a σ u ≤ 13*(I+25*CG)*Real.exp (C4*a) ∧
      Tendsto (fun ε => psiSlice D r φ a σ ε u) (𝓝[>] 0) (𝓝 (psiSlice D r φ a σ 0 u)) ∧
      Tendsto (fun ε => psiCutoffBulk D r φ a σ ε u) (𝓝[>] 0) (𝓝 (psiBulk D r φ a σ u)) := by
  intro σ δ c4 CG C4 I
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ hm).1
  have hR0 : 0 ≤ R := hd.1.le
  have hC4 : 0 ≤ C4 := by dsimp only [C4]; positivity
  have hLp : 0 ≤ uB D r a := by
    have hh := (uB_strictMono hd hDp hΛ ha.le).monotoneOn ⟨le_rfl,ha.le⟩ ⟨ha.le,le_rfl⟩ ha.le
    simpa only [uB,intervalIntegral.integral_same] using hh
  have hCG : 0 ≤ CG := add_nonneg (psiSourceConstant_nonneg hS hLp hR0) (by positivity)
  have hI : 0 ≤ I := by
    have hp : (0,a) ∈ deltaP a := mem_deltaP_iff.mpr ⟨le_rfl,ha.le,le_rfl,ha⟩
    have hr := (hd.2.2.2.2.2.2.1 _ (hDp hp)).1
    apply intervalIntegral.integral_nonneg hr
    intro y hy
    exact mul_nonneg (Real.rpow_nonneg hy.1 _) (sq_nonneg _)
  have hgr := psi_cutoff_gronwall hΛ hd hf hρ hm ha hDp hv ha2 hA hAt hE hS hpt hptw hens
  intro u hu
  obtain ⟨M,_,_,he,hcut⟩ := hgr u hu
  have huData := psi_exhaustion_actual hΛ hd hf hDp hv hu (σ:=σ) (by norm_num [σ])
    (Real.exp_nonneg (C4*uB D r u)) he (fun ε hε => (hcut ε hε).2.2.2)
  refine ⟨huData.1,huData.2.1,?_,huData.2.2.2⟩
  apply huData.2.2.1.trans
  have ht := (bondi_time_le_model hΛ hd ha hDp hv hu).trans hu.2.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hC4))
    (by positivity)

/-- Graph node MG-PSIp (MASS-GAP L1132–1163): both uncut energies
and the actual pointwise derivative bound with the literal K_Psi sharp.
The only analytic inputs are the full-slice H1–H3 bounds specified by the
source sharp-constant setting; the proof adds no unproved analytic premise. -/
theorem mgPsiPrime_sharp {k : ℕ} {Λ R a ρ₀ A At E S : ℝ} {d : ℝ → ℝ}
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
    let I := psiSlice D r φ a σ 0 0
    let K := Real.sqrt (13*(I+25*CG)*Real.exp (C4*a))
    (∀ u ∈ Ico 0 a, psiSlice D r φ a σ 0 u+psiBulk D r φ a σ u ≤
      13*(I+25*CG)*Real.exp (C4*a)) ∧
    (∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
      |partialV (bondiImage D r a) (bondiW D r φ a) q| ≤ K*q.2^(-1+σ/2)) := by
  intro σ δ c4 CG C4 I K
  have hdata := psi_uncut_estimates hΛ hd hf hρ hm ha hDp hv ha2 hA hAt hE hS hpt hptw hens
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hSq : 13*(I+25*CG)*Real.exp (C4*a) ≤ K^2 := by
    by_cases h : 0 ≤ 13*(I+25*CG)*Real.exp (C4*a)
    · exact (Real.sq_sqrt h).ge
    · exact (le_of_not_ge h).trans (sq_nonneg K)
  refine ⟨fun u hu => (hdata u hu).2.2.1,?_⟩
  rintro q ⟨⟨t,v⟩,hp,rfl⟩ hpos
  have ht : t ∈ Ico 0 a := ⟨hp.1,hp.2.2.2⟩
  have hvI : v ∈ Icc t a := ⟨hp.2.1,hp.2.2.1⟩
  have hrB : r (t,v) ≤ r (t,a) := (radius_slice_strictMono hd hDp hv ht).monotoneOn hvI
    ⟨ht.2.le,le_rfl⟩ hp.2.2.1
  have hbulk : 0 ≤ psiBulk D r φ a σ t := by
    apply setIntegral_nonneg (truncBondi_isCompact hΛ hd hDp ht.1 ht.2).1.isClosed.measurableSet
    rintro q ⟨p,hp,rfl⟩
    exact psiBulkDensity_nonneg D r φ a σ (hd.2.2.2.2.2.2.1 _ (hDp hp.1)).1
  have hslice : psiSlice D r φ a σ 0 t ≤ K^2 := by
    have hh := (hdata t ht).2.2.1.trans hSq
    linarith only [hh,hbulk]
  exact (psi_pointwise_of_slice_energy hΛ hd hf ha hDp hv (by norm_num [σ]) hK ht
    ⟨hpos,hrB⟩ (hdata t ht).1 hslice).2

end CriticalCollapse.MgEndB
