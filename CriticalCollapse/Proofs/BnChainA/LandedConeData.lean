module

public import CriticalCollapse.Proofs.BnChainA.ConeDataGeometry
public import CriticalCollapse.Proofs.BnChainA.ConeDataInterval
public import CriticalCollapse.Proofs.BnChainA.LapseRescaling
public import CriticalCollapse.Proofs.Prio9.BackgroundChart
public import CriticalCollapse.Proofs.Prio9.BackgroundCentre
public import CriticalCollapse.Proofs.BnChainA.PhysicalBackground

@[expose] public section
namespace CriticalCollapse.BnChainA
open Set Filter Topology B0 B0x287 B0ChainB DoubleNull Elem EpsChainA
open scoped ContDiff

/-- Graph node BN-02: all five cone-data
clauses and the actual positive unique ODE lapses follow from one full SOL
triple and its entire positive exterior row. Monotonicity is proved from
that same solution. This analytic application is instantiated below. -/
theorem bn02_coneData_of_solution (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∀ uIn ∈ Ioo (-U) (0:ℝ), ∀ V0 ∈ Ioc (0:ℝ) 1,
    ∃ εCap > 0, ∀ (κ : ℝ) (Ω2 r φ : ℝ × ℝ → ℝ),
    ∀ (hsolution : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u)=0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u)=0 ∧
        φ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u)/
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2),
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
        ∀ V ∈ Icc VC V0, G V=OB V) := by
  obtain ⟨U,hU,hU1,cones⟩ := nonCollapsingData_canonicalCone n hn Λ hΛ
  refine ⟨U,hU,?_⟩
  intro uIn huIn V0 hV0
  obtain ⟨cap,hcap,geometry⟩ := cones uIn huIn V0 hV0
  refine ⟨min cap 1,lt_min hcap zero_lt_one,?_⟩
  intro κ Ω2 r φ hsolution hExt ε hε a VC L
  have mono := b0Mono_fromSolution_of_inputs hn hΛ huIn.2 hV0.1 hsolution
  have he : ε ∈ Ioo (0:ℝ) cap := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have he1 : ε < 1 := hε.2.trans_le (min_le_right _ _)
  have geo := geometry ε he
  have ha : a ∈ Ico uIn 0 := ⟨geo.1.le,geo.2.1⟩
  have hVC : VC < 0 := geo.2.2.2.2.2.2.2.1
  have hstart : a < GammaCe.inverseOutgoingChart n VC := geo.2.2.2.2.2.2.2.2.1
  obtain ⟨cr,cp,crB,cpB,dr,drB,matchR,matchP,centreR⟩ :=
    nonCollapsingData_backgroundTraces_of_fullInputs hn hΛ huIn.2 hV0.1
      hsolution hExt ha hVC hstart
  obtain ⟨_,_,O,OB,R,P,G,ψ,cO,pO,O0,dO,uO,cOB,pOB,OB0,dOB,uOB,overlap,
    cR,cP,cG,pR,pG,R0,minus,plus,outer,cψ,trace,uniqueψ,develop⟩ :=
    nonCollapsingDataOnUEpsilonDefinition_of_sourceTraces (by omega) hε.1 hVC hV0.1
      hstart cr cp crB cpB dr drB matchR matchP centreR
  have hn1 : 1 ≤ n := by omega
  have hRaw (V : ℝ) (hV : V ∈ Icc L V0) : R V=r (a,V) ∧ P V=(1-ε)*φ (a,V) := by
    by_cases hneg : V < 0
    · have hh := minus V ⟨hV.1,hneg⟩
      constructor
      · simpa only [GammaCe.inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn1 hneg] using hh.1
      · simpa only [GammaCe.inverseOutgoingChart_eq_b0vOfV,b0Vchart_b0vOfV hn1 hneg] using hh.2.1
    · exact ⟨(plus V ⟨hVC.le.trans (le_of_not_gt hneg),hV.2⟩).1,
        (plus V ⟨hVC.le.trans (le_of_not_gt hneg),hV.2⟩).2.1⟩
  obtain ⟨gammas,vertex,scale⟩ := bn02_background_cone_formulas hn huIn.2 hV0.1 hε.1
    ha hVC hstart hsolution mono pO O0 dO pOB OB0 dOB drB
  have bounds := (bn02_lapse_scale_bounds (b0c n^2) (sq_nonneg _)).1 ε ⟨hε.1,he1⟩
  have hLV : L ≤ V0 := (b0Vchart_neg ha.2).le.trans hV0.1.le
  have radial : ContDiffOn ℝ 3 ψ (Icc 0 (r (a,V0))) := by
    rwa [(hRaw V0 ⟨hLV,le_rfl⟩).1] at cψ
  refine ⟨O,OB,R,P,G,ψ,hRaw,gammas,⟨R0,vertex,O0⟩,
    ⟨scale,bounds⟩,⟨radial,?_⟩,cO,pO,dO,uO,cOB,pOB,OB0,dOB,uOB,overlap,cR,cP,cG,pG,?_,?_⟩
  · intro V hV
    rw [← (hRaw V hV).1,trace V hV,(hRaw V hV).2]
  · intro V hV
    exact (minus V hV).2.2
  · intro V hV
    exact (plus V hV).2.2


/-- Graph node BN-02: construct the actual
Def. 6.1 data on ONE background supplied by landed full IN51 and physical
pasting. All FIVE clauses, both positive unique lapse ODEs and overlap,
vertex, fixed positive rescaling bounds and C3 area-radius data hold.
No named predecessor remains; every field identification is proved.
Background and geometric cutoffs precede epsilon and the characteristic data. -/
theorem bn02_from_landed_source (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar : ℝ, 0 < U ∧ 0 < Vstar ∧
    ∀ uIn V0 : ℝ, |uIn| ≤ U → uIn < 0 → 0 < V0 → V0 ≤ Vstar →
    ∃ εCap > 0, ∃ Ω2 r φ : ℝ × ℝ → ℝ,
    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω2 r φ ∧
      (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω2) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0, r (u,b0VGamma n u)=0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω2 r (u,b0VGamma n u)=0 ∧
        φ (u,b0VGamma n u)=-b0c n*Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u)/
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1))=1/2) ∧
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
        ∀ V ∈ Icc VC V0, G V=OB V) := by
  obtain ⟨UC,hUC,cones⟩ := bn02_coneData_of_solution n hn Λ hΛ
  obtain ⟨UB,VB,hUB,hVB,background⟩ := bn02_background_source n hn Λ hΛ
  refine ⟨min UB (UC/2),min VB 1,lt_min hUB (by positivity),lt_min hVB zero_lt_one,?_⟩
  intro uIn V0 hu huIn hV0 hVstar
  have huB : |uIn| ≤ UB := hu.trans (min_le_left _ _)
  have huC : uIn ∈ Ioo (-UC) (0:ℝ) := by
    refine ⟨?_,huIn⟩
    have hh : |uIn| ≤ UC/2 := hu.trans (min_le_right _ _)
    linarith [neg_abs_le uIn]
  have hV1 : V0 ∈ Ioc (0:ℝ) 1 := ⟨hV0,hVstar.trans (min_le_right _ _)⟩
  obtain ⟨cap,hcap,data⟩ := cones uIn huC V0 hV1
  obtain ⟨Ω2,r,φ,hs,hExt⟩ := background uIn V0 huB huIn hV0 (hVstar.trans (min_le_left _ _))
  exact ⟨cap,hcap,Ω2,r,φ,hs,data (kappaLN n (b0c n) Λ) Ω2 r φ hs hExt⟩

end CriticalCollapse.BnChainA
