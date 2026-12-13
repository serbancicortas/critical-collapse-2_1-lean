module

public import CriticalCollapse.Proofs.MgEndB.PsiOwner
public import CriticalCollapse.Proofs.Mgi284.SharpOwner4
public import CriticalCollapse.Proofs.CentreGauge2.ConeMono

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set Filter Topology MeasureTheory Mg155 Cont180 Mgd230 Mgv242 Mgp282 Mgh1290
open scoped NNReal

/-- MG-PSIp / MG-THM: every filled punctured candidate triangle has
its first missing point at its own cutoff a/2. The landed complete sharp
constants therefore apply, with no first-missing hypothesis added to the
consumer. All constants are chosen before the time or point quantified below. -/
theorem mgPsiPrime_candidate {Λ R ρ₀ a : ℝ} {d : ℝ → ℝ}
    {D : Set (ℝ×ℝ)} {Ω r φ : ℝ×ℝ → ℝ}
    (hΛ : Λ < 0) (hf : ContDiffOn ℝ 3 d (Icc 0 R))
    (hρ : ρ₀ ∈ Ioc 0 R) (hm : Elem.dataMass Λ R d ρ₀ < 1)
    (hmax : IsMaximalDevelopment 2 Λ R d D Ω r φ)
    (ha : 0 < a) (haρ : a ≤ 2*ρ₀) (ho : (a,a) ∉ D)
    (hfill : deltaP a ⊆ D ∩ {q:ℝ×ℝ | q.2 ≤ 2*ρ₀}) :
    ∃ CG C4 : ℝ≥0,
      let σ : ℝ := 1/100
      let I := psiSlice D r φ a σ 0 0
      let K := Real.sqrt (13*(I+25*CG)*Real.exp (C4*a))
      (∀ u ∈ Ico 0 a, psiSlice D r φ a σ 0 u+psiBulk D r φ a σ u ≤
        13*(I+25*CG)*Real.exp (C4*a)) ∧
      (∀ q ∈ bondiDomain D r 0 a, 0 < q.2 →
        |partialV (bondiImage D r a) (bondiW D r φ a) q| ≤ K*q.2^(-1+σ/2)) := by
  let hd := hmax.1
  have hDp : deltaP a ⊆ D := fun _ hp => (hfill hp).1
  have hv : ∀ p ∈ deltaP a, 0 < partialV D r p := fun p hp =>
    ((mgReg_regularRegion hΛ hd hρ hm).2.2 p (hfill hp).1 (hfill hp).2).1
  have haR : a ≤ 2*R := haρ.trans (by linarith only [hρ.2])
  have hhalf : a/2 ∈ Ioc 0 R := ⟨by positivity,by linarith only [haR]⟩
  have hmhalf : Elem.dataMass Λ R d (a/2) < 1 :=
    ((CentreGauge2.mgConeMono_of_neg hΛ hd).2 ⟨hhalf.1.le,hhalf.2⟩ ⟨hρ.1.le,hρ.2⟩
      (by linarith only [haρ])).trans_lt hm
  have haPoint : (a,a) ∈ (domainOfDependence R \ D) ∩ {q:ℝ×ℝ | q.2 ≤ 2*(a/2)} :=
    ⟨⟨⟨ha.le,le_rfl,haR⟩,ho⟩,by change a ≤ 2*(a/2); linarith⟩
  have haFirst : IsLeast {t | ∃ v, (t,v) ∈ (domainOfDependence R \ D) ∩
      {q:ℝ×ℝ | q.2 ≤ 2*(a/2)}} a := by
    refine ⟨⟨a,haPoint⟩,?_⟩
    rintro t ⟨v,hq⟩
    by_contra hle
    have ht : t < a := not_le.mp hle
    exact hq.1.2 (hDp (mem_deltaP_iff.mpr ⟨hq.1.1.1,hq.1.1.2.1,by have hcutle : v ≤ 2*(a/2) := hq.2; linarith only [hcutle],ht⟩))
  have hvFirst : IsLeast {v | (a,v) ∈ (domainOfDependence R \ D) ∩
      {q:ℝ×ℝ | q.2 ≤ 2*(a/2)}} a :=
    ⟨haPoint,fun _ hq => hq.1.1.2.1⟩
  let δh := 1-Elem.dataMass Λ R d (a/2)
  have hδh : 0 < δh := by dsimp only [δh]; linarith only [hmhalf]
  let θ := δh^3/(2000*(1+|Λ|))
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  let u0 := max 0 (a-θ)
  have hu0 : u0 ∈ Ico 0 a := ⟨le_max_left _ _,max_lt ha (by linarith only [hθ])⟩
  have hp0 : (u0,a) ∈ deltaP a := mem_deltaP_iff.mpr ⟨hu0.1,hu0.2.le,le_rfl,hu0.2⟩
  have hS1 : r (u0,a) ≤ θ := by
    have hh := (BpMon4.gt08_radiusFlatBound hd hΛ (hDp hp0)).2
    have hu0b : a-θ ≤ u0 := le_max_right _ _
    linarith only [hh,hu0b,hθ]
  let I0 := sSup ((fun y => bondiX D r φ a (uB D r u0,y)^2) '' Icc 0 (r (u0,a))) +
    ∫ y in (0:ℝ)..r (u0,a), partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u0,y)^2
  let Iw := ∫ y in (0:ℝ)..r (u0,a), y^(-(1/100:ℝ))*
    partialV (bondiImage D r a) (bondiPsi D r φ a) (uB D r u0,y)^2
  let A0 := Real.sqrt (max 0 (1000*I0))+1
  let At0 := Real.sqrt (max 0 (1000*Iw))+1
  have hnum (x:ℝ) : x ≤ (Real.sqrt (max 0 (1000*x))+1)^2/1000 := by
    have hh := Real.sq_sqrt (le_max_left (0:ℝ) (1000*x))
    have hx := le_max_right (0:ℝ) (1000*x)
    have hn := Real.sqrt_nonneg (max 0 (1000*x))
    nlinarith only [hh,hx,hn]
  have hA0 : 0 < A0 := by dsimp only [A0]; linarith only [Real.sqrt_nonneg (max 0 (1000*I0))]
  have hAt0 : 0 < At0 := by dsimp only [At0]; linarith only [Real.sqrt_nonneg (max 0 (1000*Iw))]
  obtain ⟨As,_,Ats,_,Es,hEs,Ss,hSs,hAs,hAts,hH1,_,_,_,_,_,_,hens,_,_,_,_,hoff⟩ :=
    Mgi284.mgPsiPrimeSharpConstants_complete hmax hΛ hf hhalf hmhalf haFirst hvFirst hu0 rfl hS1
      hA0 hAt0 (hnum I0) (hnum Iw)
  have hH1' : ∀ q ∈ bondiDomain D r 0 a, |q.2*bondiX D r φ a q| ≤ As := by
    intro q hq
    exact (hH1 q hq).2.2.trans (by linarith only [hAs])
  let σ : ℝ := 1/100
  let δ := 1-Elem.dataMass Λ R d ρ₀
  let c4 := |Λ| * (4*(As+Ats)/(δ*Real.sqrt σ))*Es/2
  let CG := psiSourceConstant Λ δ σ As Ats Es Ss (uB D r a) R+240*c4^2*R^5*uB D r a*Es^2
  let C4 := 3*|Λ| *R/δ+25*(2*|Λ| *As^2/δ)^2*R^3+|Λ| /δ*(2/σ)^2*R+1500*c4^2*R^(5+σ)
  have hδ : 0 < δ := (mgReg_regularRegion hΛ hd hρ hm).1
  have hR0 : 0 ≤ R := hd.1.le
  have hLp : 0 ≤ uB D r a := by
    have hh := (uB_strictMono hd hDp hΛ ha.le).monotoneOn ⟨le_rfl,ha.le⟩ ⟨ha.le,le_rfl⟩ ha.le
    simpa only [uB,intervalIntegral.integral_same] using hh
  have hCG : 0 ≤ CG := add_nonneg (psiSourceConstant_nonneg hSs.le hLp hR0) (by positivity)
  have hC4 : 0 ≤ C4 := by dsimp only [C4]; positivity
  refine ⟨⟨CG,hCG⟩,⟨C4,hC4⟩,?_⟩
  exact mgPsiPrime_sharp hΛ hd hf hρ hm ha hDp hv haρ hAs.le hAts.le hEs.le hSs.le hH1' hoff hens

end CriticalCollapse.MgEndB
