module

public import CriticalCollapse.Proofs.MgEndB.PsiCutoffEnergy
public import CriticalCollapse.Proofs.MgEndB.SourceCutoff
public import CriticalCollapse.Proofs.MgEndB.PsiInitial

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgp282 Mgh1290 Mgh1o297

/-- MG-PSIp#gronwall: insert the source-square bound and the full
initial-cone energy without changing either numerical coefficient. -/
theorem psi_insert_source {s b i ie e f k j cg c : ℝ}
    (h1 : s+b/12 ≤ ie+e+25*f+k*j) (h2 : 25*f ≤ 25*cg+c*j) (hi : ie ≤ i) :
    s+b/12 ≤ i+25*cg+e+(k+c)*j := by
  nlinarith only [h1,h2,hi]

/-- MG-PSIp#gronwall, MASS-GAP L1160: the full actual scalar energy
inequality, with the exact sharp consumer constant, data-cone initial
energy, fixed C4 and explicit vanishing cutoff error. -/
theorem psi_scalar_inequality {k : ℕ} {Λ R a ρ₀ u ε A At E S M : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ×ℝ)} {Ω r φ : ℝ×ℝ → ℝ}
    (hΛ : Λ < 0) (hd : IsDevelopment k Λ R d D Ω r φ)
    (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (ha : 0 < a) (hDp : deltaP a ⊆ D) (hv : ∀ p ∈ deltaP a, 0 < partialV D r p)
    (ha2 : a ≤ 2*ρ₀) (hu : u ∈ Ico 0 a) (hε : ε ∈ Ioc 0 (r (u,a)))
    (hA : 0 ≤ A) (hAt : 0 ≤ At) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hpt : ∀ q ∈ bondiDomain D r 0 a, |q.2*bondiX D r φ a q| ≤ A)
    (hptw : ∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
      |bondiX D r φ a q| ≤ (A+At)*q.2^(-1+(1/100:ℝ)/2))
    (hens : ∀ t ∈ Ico 0 a,
      (∫ y in (0:ℝ)..r (t,a), y*partialV (bondiImage D r a) (bondiW D r φ a) (uB D r t,y)^2) ≤ E^2 ∧
      (∫ y in (0:ℝ)..r (t,a),
        (bondiW D r φ a (uB D r t,y)-bondiGamBar D r a (uB D r t,y)*bondiX D r φ a (uB D r t,y))^2/y) ≤ E^2 ∧
      (∫ y in (0:ℝ)..r (t,a), y*partialV (bondiImage D r a) (bondiX D r φ a) (uB D r t,y)^2) ≤ S)
    (hM : ∀ q ∈ truncBondi D r a u,
      |partialV (bondiImage D r a) (bondiW D r φ a) q| ≤ M) :
    let σ : ℝ := 1/100
    let δ := 1-Elem.dataMass Λ R d ρ₀
    let c4 := |Λ| * (4*(A+At)/(δ*Real.sqrt σ))*E/2
    let CG := psiSourceConstant Λ δ σ A At E S (uB D r a) R+240*c4^2*R^5*uB D r a*E^2
    let C4 := 3*|Λ| *R/δ+25*(2*|Λ| *A^2/δ)^2*R^3+|Λ| /δ*(2/σ)^2*R+1500*c4^2*R^(5+σ)
    let e := (1/2:ℝ)*(1+|Λ| *R^2/δ)*a*ε^(1-σ)*M^2+|Λ| /δ*(2/σ)*M^2*ε^(3-σ)*a
    psiSlice D r φ a σ ε u+psiCutoffBulk D r φ a σ ε u/12 ≤
      psiSlice D r φ a σ 0 0+25*CG+e+C4*(∫ s in (0:ℝ)..uB D r u,
        psiSlice D r φ a σ ε (Function.invFunOn (uB D r) (Icc 0 a) s)) := by
  intro σ δ c4 CG C4 e
  have henergy := psi_cutoff_energy hΛ hd hf hρ hm hDp hv ha2 hu hε hpt hM
  have hsec : ∀ t ∈ Ico 0 a, ∀ y ∈ Ioc 0 (r (t,a)), (uB D r t,y) ∈ bondiDomain D r 0 a := by
    intro t ht y hy
    obtain ⟨v,_,hp,he⟩ := section_mem hΛ hd hDp hv ⟨le_rfl,ha⟩ ht ⟨hy.1.le,hy.2⟩
    exact ⟨(t,v),mem_deltaP_iff.mp hp,he⟩
  have hsource := psi_source_cutoff hΛ hd hf hρ hm ha hDp hv ha2 hA hAt hE hS
    (fun t ht y hy => hpt _ (hsec t ht y hy))
    (fun t ht y hy => hptw _ (hsec t ht y hy) hy.1) hens u hu ε hε
  have hsource25 := mul_le_mul_of_nonneg_left hsource (show (0:ℝ) ≤ 25 by norm_num)
  have hinit := (psi_initial_energy (σ:=σ) hΛ hd hf ha hDp hv (by norm_num [σ])).2.1
  have hcone : (0,a) ∈ initialCone R := ⟨rfl,ha.le,MassGap194.a_le_two_R hd ha hDp⟩
  have hr0 : r (0,a) = a/2 := (hd.2.2.2.2.2.2.2.2 _ hcone).1
  have hε0 : 0 ≤ ε := hε.1.le
  have hεR : ε ≤ r (0,a) := hε.2.trans
    (radius_decreasing hd hΛ hDp hv ⟨le_rfl,ha⟩ hρ hm ha2 hu hu.2.le le_rfl)
  rw [← hr0] at hinit
  have hinitmono : psiSlice D r φ a σ ε 0 ≤ psiSlice D r φ a σ 0 0 := by
    dsimp only [psiSlice]
    rw [show uB D r 0 = 0 by simp [uB]]
    exact intervalIntegral.integral_mono_interval hε0 hεR le_rfl
      (ae_restrict_of_forall_mem measurableSet_Ioc (fun y hy =>
        mul_nonneg (Real.rpow_nonneg hy.1.le _) (sq_nonneg _))) hinit
  dsimp only at henergy hsource25
  let J := ∫ s in (0:ℝ)..uB D r u,
    psiSlice D r φ a σ ε (Function.invFunOn (uB D r) (Icc 0 a) s)
  let I := psiSlice D r φ a σ 0 0
  let Iε := psiSlice D r φ a σ ε 0
  let B := psiCutoffBulk D r φ a σ ε u
  let Su := psiSlice D r φ a σ ε u
  let F := ∫ s in (0:ℝ)..uB D r u, ∫ y in ε..r (Function.invFunOn (uB D r) (Icc 0 a) s,a),
    y^(1-σ)*sourceG (bondiImage D r a) (bondiGamBar D r a) (bondiX D r φ a) (s,y)^2
  let κ := 3*|Λ| *R/δ+25*(2*|Λ| *A^2/δ)^2*R^3+|Λ| /δ*(2/σ)^2*R
  have h1 : Su+B/12 ≤ Iε+e+25*F+κ*J := henergy
  have h2 : 25*F ≤ 25*CG+1500*c4^2*R^(5+σ)*J := by
    convert hsource25 using 1
    dsimp only [CG,c4]
    ring
  change Iε ≤ I at hinitmono
  exact psi_insert_source h1 h2 hinitmono

/-- MG-PSIp#gronwall: both physical error powers tend to zero on the
positive-cutoff filter; the compact bound is fixed before that limit. -/
theorem psi_cutoff_error_tendsto (Λ R δ a M : ℝ) :
    Tendsto (fun ε:ℝ => (1/2:ℝ)*(1+|Λ| *R^2/δ)*a*ε^(1-(1/100:ℝ))*M^2+
      |Λ| /δ*(2/(1/100:ℝ))*M^2*ε^(3-(1/100:ℝ))*a) (𝓝[>] 0) (𝓝 0) := by
  have hp (p:ℝ) (h:0<p) : Tendsto (fun ε:ℝ => ε^p) (𝓝[>] 0) (𝓝 0) := by
    have hh := (Real.continuous_rpow_const h.le).continuousAt (x:=0)
    simpa only [Real.zero_rpow h.ne'] using hh.tendsto.mono_left nhdsWithin_le_nhds
  have h1 := (((hp (1-(1/100:ℝ)) (by norm_num)).const_mul
    ((1/2:ℝ)*(1+|Λ| *R^2/δ)*a)).mul_const (M^2))
  have h2 := (((hp (3-(1/100:ℝ)) (by norm_num)).const_mul
    (|Λ| /δ*(2/(1/100:ℝ))*M^2)).mul_const a)
  simpa only [mul_zero,zero_mul,add_zero] using h1.add h2

end CriticalCollapse.MgEndB
