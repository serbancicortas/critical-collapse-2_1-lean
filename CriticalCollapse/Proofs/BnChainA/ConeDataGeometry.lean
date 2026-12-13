module

public import CriticalCollapse.Proofs.BnChainA.ConeDataFormula
public import CriticalCollapse.Proofs.BnChainA.ConeDataInterval
public import CriticalCollapse.Proofs.BnChainA.LapseRescaling
public import CriticalCollapse.Proofs.Prio9.BackgroundChart
public import CriticalCollapse.Proofs.Prio9.BackgroundCentre

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem

/-- Graph node BN-02(ii)–(iv), actual two-chart data application
. Full source solution/centre and monotonicity
clauses supply the frozen background; the actual two positive ODE solutions
supply the data. The matching quotient is derived from the original chart
Jacobian and then propagated. This analytic application neither assumes a
perturbed spacetime solution nor names a fragment as a B0-BG export. -/
theorem bn02_background_cone_formulas {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn V0 ε VC : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ} {O OB : ℝ → ℝ}
    (huIn : uIn < 0) (hV0 : 0 < V0) (hε : 0 < ε)
    (ha : uEps ε ∈ Ico uIn 0) (hVC : VC < 0)
    (hstart : uEps ε < GammaCe.inverseOutgoingChart n VC)
    (hSol : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u)=0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u)=0 ∧
        φ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u)/
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2)
    (hMono : ∀ p ∈ b0D uIn,
      partialV (b0D uIn) (fun q => r (toUV n q)) p=1/2+(|Λ|/2)*
        ∫ u' in p.1..p.2, paperLapse n Ω2 (u',p.2)*r (toUV n (u',p.2)) ∧
      1/2 ≤ partialV (b0D uIn) (fun q => r (toUV n q)) p ∧
      (p.2-p.1)/2 ≤ r (toUV n p))
    (pO : ∀ v ∈ Ico (uEps ε) 0, 0 < O v) (O0 : O (uEps ε)=1)
    (dO : ∀ v ∈ Ico (uEps ε) 0, HasDerivWithinAt (fun t => Real.log (O t))
      (Eps290.interiorLapseCoefficient (uEps ε) ε (fun t => r (uEps ε,b0Vchart n t))
        (fun t => φ (uEps ε,b0Vchart n t)) v) (Ico (uEps ε) 0) v)
    (pOB : ∀ V ∈ Icc VC V0, 0 < OB V)
    (OB0 : OB VC=2*(n:ℝ)*|VC|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n VC))
    (dOB : ∀ V ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log (OB t))
      (Eps290.exteriorLapseCoefficient VC V0 ε (fun t => r (uEps ε,t))
        (fun t => φ (uEps ε,t)) V) (Icc VC V0) V)
    (drB : ∀ V ∈ Icc VC V0,
      0 < derivWithin (fun t => r (uEps ε,t)) (Icc VC V0) V) :
    let a := uEps ε
    ((∀ v ∈ Ico a 0,
      Real.log (O v/partialV (b0D uIn) (fun p => r (toUV n p)) (a,v)) =
        (1-ε)^2*Real.log (paperLapse n Ω2 (a,v)/
          partialV (b0D uIn) (fun p => r (toUV n p)) (a,v))+ε*(2-ε)*Real.log 2) ∧
     ∀ V ∈ Icc VC V0,
      Real.log (OB V/partialV (b0P n uIn V0) r (a,V)) =
        (1-ε)^2*Real.log (Ω2 (a,V)/partialV (b0P n uIn V0) r (a,V))+ε*(2-ε)*Real.log 2) ∧
    partialV (b0D uIn) (fun p => r (toUV n p)) (a,a)=1/2 ∧
    ∀ V ∈ Icc 0 V0,
      OB V/bnTildeJacobian n uIn V0 Ω2 r ε V=|a|^(-ε*b0c n^2*(2-ε))*Ω2 (a,V) := by
  intro a
  have hn1 : 1 ≤ n := by omega
  have hLVC : b0VGamma n a < VC := by
    have hs : a < b0vOfV n VC := by
      simpa only [← GammaCe.inverseOutgoingChart_eq_b0vOfV] using hstart
    have hh := (b0Vchart_lt_iff hn1 ha.2 (b0vOfV_neg hVC)).mpr hs
    simpa only [b0VGamma,b0Vchart_b0vOfV hn1 hVC] using hh
  obtain ⟨paper,derivV,mass⟩ := Prio9.bn06_backgroundChart hn huIn hV0 hSol.1
  have centre := Prio9.bn06_backgroundCentreData (GtMisc.gt19_solution_two paper)
    (fun t ht => by simpa only [toUV,b0VGamma] using (hSol.2.2 t ht).1)
    (fun t ht => by
      rw [derivV (t,t) ⟨ht.1,le_rfl,ht.2⟩]
      exact (hSol.2.2 t ht).2.2.2)
    (fun t ht => by
      rw [mass (t,t) ⟨ht.1,le_rfl,ht.2⟩]
      exact (hSol.2.2 t ht).2.1)
    (fun t ht => by simpa only [toUV,b0VGamma] using (hSol.2.2 t ht).2.2.1)
    (fun p hp => (hMono p hp).2.2)
  have cone : ∀ v ∈ Ico a 0, (a,v) ∈ b0D uIn := fun v hv => ⟨ha.1,hv.1,hv.2⟩
  have pos : ∀ v ∈ Ico a 0, 0 < partialV (b0D uIn) (fun p => r (toUV n p)) (a,v) := by
    intro v hv
    linarith only [(hMono (a,v) (cone v hv)).2.1]
  have vert := centre.2 (a,a) ⟨ha.1,le_rfl,ha.2⟩ rfl
  have gammaI := bn02_interior_lapse_formula paper cone pos vert.2.2.2.2.1 vert.1 pO O0 dO
  have coneB : ∀ V ∈ Icc VC V0, (a,V) ∈ b0P n uIn V0 :=
    fun V hV => ⟨ha.1,ha.2,hLVC.le.trans hV.1,hV.2⟩
  have posB : ∀ V ∈ Icc VC V0, 0 < partialV (b0P n uIn V0) r (a,V) := by
    intro V hV
    have hd := (B0.hasDerivWithinAt_vslice
      (hSol.1.2.2.2.1.differentiableOn (by norm_num) _ (coneB V hV)) coneB).derivWithin
        (uniqueDiffOn_Icc (hVC.trans hV0) V hV)
    rw [← hd]
    exact drB V hV
  let vC := GammaCe.inverseOutgoingChart n VC
  have hvC : vC ∈ Ico a 0 := ⟨hstart.le,by
    dsimp [vC]; rw [GammaCe.inverseOutgoingChart_eq_b0vOfV]; exact b0vOfV_neg hVC⟩
  let J := 2*(n:ℝ)*|VC|^((2*n-1:ℕ):ℝ)
  have hJ : 0 < J := by
    dsimp only [J]
    rw [← GammaCe.outgoingJacobian_sourceFormula n hVC]
    exact GammaCe.outgoingJacobian_pos hn1 hVC
  have hcast : ((2*n-1:ℕ):ℝ)=2*(n:ℝ)-1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2*n)]
    norm_num
  have hcoord : b0Vchart n vC=VC := by
    dsimp [vC]; rw [GammaCe.inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn1 hVC]
  have hdv : partialV (b0D uIn) (fun p => r (toUV n p)) (a,vC) =
      partialV (b0P n uIn V0) r (a,VC)/J := by
    simpa only [toUV,b0VGamma,hcoord,J,hcast] using derivV (a,vC) (cone vC hvC)
  have hw : paperLapse n Ω2 (a,vC)=Ω2 (a,VC)/J := by
    simp only [paperLapse,toUV,hcoord,J,hcast]
  have init : Real.log (OB VC/partialV (b0P n uIn V0) r (a,VC)) =
      (1-ε)^2*Real.log (Ω2 (a,VC)/partialV (b0P n uIn V0) r (a,VC))+
        ε*(2-ε)*Real.log 2 := by
    have hh := gammaI vC hvC
    rw [hdv,hw] at hh
    rw [OB0]
    change Real.log (J*O vC/partialV (b0P n uIn V0) r (a,VC)) = _
    have p : O vC/(partialV (b0P n uIn V0) r (a,VC)/J) =
        J*O vC/partialV (b0P n uIn V0) r (a,VC) := by
      rw [div_div_eq_mul_div,mul_comm (O vC) J]
    have q : (Ω2 (a,VC)/J)/(partialV (b0P n uIn V0) r (a,VC)/J) =
        Ω2 (a,VC)/partialV (b0P n uIn V0) r (a,VC) := by
      exact div_div_div_cancel_right₀ hJ.ne' _ _
    rwa [p,q] at hh
  have gammaB := bn02_interval_lapse_formula (hVC.trans hV0) hSol.1 coneB posB pOB dOB init
  have extSub : regionExt uIn V0 ⊆ b0P n uIn V0 := fun p hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have derivExt (V : ℝ) (hV : V ∈ Icc 0 V0) :
      partialV (regionExt uIn V0) r (a,V)=partialV (b0P n uIn V0) r (a,V) :=
    Model2.partialV_subset extSub (CovRootA.uniqueDiffOn_regionExt hV0)
      ⟨ha.1,ha.2,hV⟩
      (hSol.1.2.2.2.1.differentiableOn (by norm_num) _ (coneB V ⟨hVC.le.trans hV.1,hV.2⟩))
  have scale (V : ℝ) (hV : V ∈ Icc 0 V0) := bn02_actual_lapse_rescaling (n := n) hε
    (hSol.1.2.2.2.2.2.1 _ (coneB V ⟨hVC.le.trans hV.1,hV.2⟩))
    (pOB V ⟨hVC.le.trans hV.1,hV.2⟩)
    (by rw [derivExt V hV]; exact posB V ⟨hVC.le.trans hV.1,hV.2⟩)
    (by rw [derivExt V hV]; exact gammaB V ⟨hVC.le.trans hV.1,hV.2⟩)
  exact ⟨⟨gammaI,gammaB⟩,vert.1,scale⟩

end CriticalCollapse.BnChainA
