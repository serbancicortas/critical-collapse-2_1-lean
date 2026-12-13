module

public import CriticalCollapse.Proofs.BnChainA.LandedConeData

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC
open scoped ContDiff
open Set B0 B0x287 Elem EpsChainA BnChainA

/-- Def. 6.1: the physical squared lapse
on the outgoing cone, using the centre-normalized expression for negative
old V and the exterior expression for nonnegative old V. -/
noncomputable def bnc09PhysicalConeLapse (n : ℕ) (uIn V0 ε : ℝ)
    (Ω2 r : ℝ × ℝ → ℝ) (V : ℝ) : ℝ :=
  let a := uEps ε
  if V < 0 then
    let v := GammaCe.inverseOutgoingChart n V
    let s := partialV (b0D uIn) (fun p => r (toUV n p)) (a,v)
    (2*(n:ℝ)*|V|^(2*(n:ℝ)-1)) *
      Real.exp ((1-ε)^2 * Real.log (paperLapse n Ω2 (a,v)/s) +
        Real.log s + ε*(2-ε)*Real.log 2)
  else
    let s := partialV (b0P n uIn V0) r (a,V)
    Real.exp ((1-ε)^2 * Real.log (Ω2 (a,V)/s) +
      Real.log s + ε*(2-ε)*Real.log 2)

/-- Graph node BN-02: on each eligible fixed
background, the explicit lapse is exactly the lapse assembled by landed BN-02
on the entire physical outgoing cone. The equality includes V = 0. -/
theorem bnc09_explicit_cone_lapse_of_landed_bn02
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ioo (-U) (0:ℝ), ∀ V0 ∈ Ioc (0:ℝ) 1,
      ∃ εCap > 0, ∀ (κ : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
        (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
          ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
        ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u)=0 ∧
          hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u)=0 ∧
          φ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
          partialV (b0P n uIn V0) r (u,b0VGamma n u)/
            (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2) →
      (∀ p ∈ regionExt uIn V0,
        κ/4*|p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) r p ∧
        0 < κ/4*|p.1|^(b0c n^2+2)) →
    ∀ ε ∈ Ioo (0:ℝ) εCap,
    let a := uEps ε
    let VC := b0VC n Λ a
    let L := b0VGamma n a
    ∃ O OB R P G ψ : ℝ → ℝ,
      (∀ V ∈ Icc L V0, R V=r (a,V) ∧ P V=(1-ε)*φ (a,V)) ∧
      ((∀ v ∈ Ico a 0,
        Real.log (O v/partialV (b0D uIn) (fun p => r (toUV n p)) (a,v)) =
          (1-ε)^2*Real.log (paperLapse n Ω2 (a,v)/
            partialV (b0D uIn) (fun p => r (toUV n p)) (a,v))+ε*(2-ε)*Real.log 2) ∧
       ∀ V ∈ Icc VC V0,
        Real.log (OB V/partialV (b0P n uIn V0) r (a,V)) =
          (1-ε)^2*Real.log (Ω2 (a,V)/partialV (b0P n uIn V0) r (a,V))+ε*(2-ε)*Real.log 2) ∧
      (R L=0 ∧ partialV (b0D uIn) (fun p => r (toUV n p)) (a,a)=1/2 ∧ O a=1) ∧
      ((∀ V ∈ Icc 0 V0,
        OB V/bnTildeJacobian n uIn V0 Ω2 r ε V = |a|^(-ε*b0c n^2*(2-ε))*Ω2 (a,V)) ∧
        (2:ℝ)^(b0c n^2) ≤ |a|^(-ε*b0c n^2*(2-ε)) ∧
        |a|^(-ε*b0c n^2*(2-ε)) ≤ (4:ℝ)^(b0c n^2)) ∧
      (ContDiffOn ℝ 3 ψ (Icc 0 (r (a,V0))) ∧
        ∀ V ∈ Icc L V0, ψ (r (a,V))=(1-ε)*φ (a,V)) ∧
      (ContDiffOn ℝ ∞ O (Ico a 0) ∧ (∀ v ∈ Ico a 0, 0 < O v) ∧
        (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (O t))
          (Eps290.interiorLapseCoefficient a ε (fun t => r (a,b0Vchart n t))
            (fun t => φ (a,b0Vchart n t)) v) (Ico a 0) v) ∧
        (∀ other : ℝ → ℝ, (∀ v ∈ Ico a 0, 0 < other v) → other a=1 →
          (∀ v ∈ Ico a 0, HasDerivWithinAt (fun t => Real.log (other t))
            (Eps290.interiorLapseCoefficient a ε (fun t => r (a,b0Vchart n t))
              (fun t => φ (a,b0Vchart n t)) v) (Ico a 0) v) → EqOn other O (Ico a 0)) ∧
        ContDiffOn ℝ 3 OB (Icc VC V0) ∧ (∀ V ∈ Icc VC V0, 0 < OB V) ∧
        OB VC=2*(n:ℝ)*|VC|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n VC) ∧
        (∀ V ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log (OB t))
          (Eps290.exteriorLapseCoefficient VC V0 ε (fun t => r (a,t))
            (fun t => φ (a,t)) V) (Icc VC V0) V) ∧
        (∀ other : ℝ → ℝ, (∀ V ∈ Icc VC V0, 0 < other V) →
          other VC=2*(n:ℝ)*|VC|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n VC) →
          (∀ V ∈ Icc VC V0, HasDerivWithinAt (fun t => Real.log (other t))
            (Eps290.exteriorLapseCoefficient VC V0 ε (fun t => r (a,t))
              (fun t => φ (a,t)) V) (Icc VC V0) V) → EqOn other OB (Icc VC V0)) ∧
        (∀ V ∈ Ico VC 0, OB V=2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V)) ∧
        ContDiffOn ℝ 4 R (Icc L V0) ∧ ContDiffOn ℝ 3 P (Icc L V0) ∧
        ContDiffOn ℝ 3 G (Icc L V0) ∧ (∀ V ∈ Icc L V0, 0 < G V) ∧
        (∀ V ∈ Ico L 0, G V=2*(n:ℝ)*|V|^((2*n-1:ℕ):ℝ)*O (GammaCe.inverseOutgoingChart n V)) ∧
        (∀ V ∈ Icc VC V0, G V=OB V) ∧
        EqOn G (bnc09PhysicalConeLapse n uIn V0 ε Ω2 r) (Icc L V0)) := by
  obtain ⟨UG,hUG,_,geom⟩ := nonCollapsingData_canonicalCone n hn Λ hΛ
  obtain ⟨UD,hUD,cone⟩ := bn02_coneData_of_solution n hn Λ hΛ
  refine ⟨min UG UD,lt_min hUG hUD,?_⟩
  intro uIn hu V0 hV0
  have huG : uIn ∈ Ioo (-UG) (0:ℝ) := ⟨by linarith [min_le_left UG UD,hu.1],hu.2⟩
  have huD : uIn ∈ Ioo (-UD) (0:ℝ) := ⟨by linarith [min_le_right UG UD,hu.1],hu.2⟩
  obtain ⟨capG,hcapG,geo⟩ := geom uIn huG V0 hV0
  obtain ⟨capD,hcapD,data⟩ := cone uIn huD V0 hV0
  refine ⟨min capG capD,lt_min hcapG hcapD,?_⟩
  intro κ Ω2 r φ hsol hExt ε hε a VC L
  have g := geo ε ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have ha : a ∈ Ico uIn 0 := ⟨g.1.le,g.2.1⟩
  have hVC : b0VC n Λ a < 0 := g.2.2.2.2.2.2.2.1
  obtain ⟨O,OB,R,P,Gactual,ψ,hRP,⟨logO,logOB⟩,hVertex,hScale,hRadial,
    cO,pO,dO,uO,cOB,pOB,OB0,dOB,uOB,hOverlap,cR,cP,cG,pG,hNeg,hPos⟩ :=
    data κ Ω2 r φ hsol hExt ε ⟨hε.1,hε.2.trans_le (min_le_right _ _)⟩
  let G := bnc09PhysicalConeLapse n uIn V0 ε Ω2 r
  have mono := B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ hu.2 hV0.1 hsol
  have extSub : regionExt uIn V0 ⊆ b0P n uIn V0 := fun p hp =>
    ⟨hp.1,hp.2.1,(b0Vchart_neg hp.2.1).le.trans hp.2.2.1,hp.2.2.2⟩
  have hEq : EqOn Gactual G (Icc L V0) := by
    intro V hV
    by_cases hv : V < 0
    · let v := GammaCe.inverseOutgoingChart n V
      have hn1 : 1 ≤ n := by omega
      have hback : b0Vchart n v = V := by
        simp only [v,GammaCe.inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn1 hv]
      have hv0 : v < 0 := by
        simpa only [v,GammaCe.inverseOutgoingChart_eq_b0vOfV] using b0vOfV_neg hv
      have hav : a ≤ v := (b0Vchart_le_iff hn1 ha.2 hv0).mp (by simpa only [hback] using (show b0Vchart n a ≤ V from hV.1))
      have hvI : v ∈ Ico a 0 := ⟨hav,hv0⟩
      have hs : 0 < partialV (b0D uIn) (fun p => r (toUV n p)) (a,v) :=
        (by norm_num : (0:ℝ) < 1/2).trans_le (mono _ ⟨ha.1,hav,hv0⟩).2.1
      have hlog := logO v hvI
      rw [Real.log_div (pO v hvI).ne' hs.ne'] at hlog
      rw [hNeg V ⟨hV.1,hv⟩]
      change _ = if V < 0 then _ else _
      rw [ite_eq_left hv]
      have hexp := congrArg Real.exp (eq_add_of_sub_eq hlog)
      rw [Real.exp_log (pO v hvI)] at hexp
      have hcast : (((2*n-1:ℕ):ℝ)) = 2*(n:ℝ)-1 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hcast,hexp]
      congr 2
      ring
    · have hv0 : 0 ≤ V := le_of_not_gt hv
      have hvB : V ∈ Icc (b0VC n Λ a) V0 := ⟨hVC.le.trans hv0,hV.2⟩
      have hp : (a,V) ∈ regionExt uIn V0 := ⟨ha.1,ha.2,hv0,hV.2⟩
      have hde := Model2.partialV_subset extSub (CovRootA.uniqueDiffOn_regionExt hV0.1)
        hp (hsol.1.2.2.2.1.differentiableOn (by norm_num) _ (extSub hp))
      have hs : 0 < partialV (b0P n uIn V0) r (a,V) := by
        rw [← hde]
        exact (hExt _ hp).2.trans_le (hExt _ hp).1
      have hlog := logOB V hvB
      rw [Real.log_div (pOB V hvB).ne' hs.ne'] at hlog
      rw [hPos V hvB]
      change _ = if V < 0 then _ else _
      rw [ite_eq_right hv]
      have hexp := congrArg Real.exp (eq_add_of_sub_eq hlog)
      rw [Real.exp_log (pOB V hvB)] at hexp
      rw [hexp]
      congr 1
      ring
  exact ⟨O,OB,R,P,Gactual,ψ,hRP,⟨logO,logOB⟩,hVertex,hScale,hRadial,
    cO,pO,dO,uO,cOB,pOB,OB0,dOB,uOB,hOverlap,cR,cP,cG,pG,hNeg,hPos,hEq⟩

end CriticalCollapse.BnChainC

