module

public import CriticalCollapse.Proofs.ExtOwnerB.AuxiliaryOwner
public import CriticalCollapse.Proofs.ExtOwnerB.DevelopedTop
public import CriticalCollapse.Proofs.P5a288.Smallness
public import CriticalCollapse.Proofs.ExtOwnerA.Complete

@[expose] public section
namespace CriticalCollapse.ExtOwnerB
open Set P5a288

/-- Graph node P:main-proposition-auxiliary-exterior-region
(source L1985–1988,L2042–2163): construct the auxiliary development and
all source estimates using the landed bootstrap-closure theorem.
The scalar estimates, top lapse/radius estimates, continuation regularity,
and independent smallness choices are instantiated within the proof.
The actual maximal development is constructed internally. Constants precede epsilon and
backgrounds, and the conclusion is stated as the source clauses directly. -/
theorem mainPropositionAuxiliaryExteriorRegion
    (n k : ℕ) (hn : 4 ≤ n) (hk : 2 ≤ k)
    (Λ κ C_H δ₁ δ₂ : ℝ) (hΛ : Λ < 0) (hκ : 0 < κ) (hCH : 1 ≤ C_H)
    (hδ₁ : 1 < δ₁) (hδ₁₂ : δ₁ < δ₂) (hδ₂ : δ₂ < Elem.b0c n^2+1) :
    ∃ Cw Clow Cdu Ctop Clapse Cr C_PA U Vstar : ℝ,
    0 < Cw ∧
    0 < Clow ∧ 0 < Cdu ∧ 0 < Ctop ∧ 0 < Clapse ∧ 0 < Cr ∧
    0 < C_PA ∧ 0 < U ∧ U ≤ 1/2 ∧ 0 < Vstar ∧ Vstar ≤ 1 ∧
    ∀ uIn ε T S : ℝ, 0 < ε → ε < -uIn → |uIn| ≤ U →
      0 < T → T ≤ Vstar → 0 < S →
    ∀ b : ExteriorCharacteristicData n k Λ κ C_H uIn ε S,
    let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
    let R := Icc uIn (-ε) ×ˢ Icc 0 T
    let w := Elem.b0c n^2+1
    ∃ y : ℝ → ℝ, ∃ m : Data223.AuxiliaryDevelopment k Λ uIn ε T S b.lapse b.radius b.scalar y,
    ContDiffOn ℝ (k+1:ℕ) y (Icc 0 T) ∧ y 0 = b.radius (-ε,0) ∧
    derivWithin y (Icc 0 T) 0 = Data223.backgroundJet S ε b.radius 1 ∧
    (R ⊆ m.domain) ∧ IsDoubleNullSolution k Λ R m.lapse m.radius m.scalar ∧
    ContDiffOn ℝ k m.scalar R ∧ ContDiffOn ℝ k (fun p => Real.log (m.lapse p)) R ∧
    ContDiffOn ℝ (k+1:ℕ) m.radius R ∧
    (R ⊆ m.domain ∧
      (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ V*|u|^(((i:ℝ)+1)*w+1+δ₁) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
          ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ V*|u|^((i:ℝ)*w+δ₂) ∧
        exteriorFluxU m.domain (Ren227.renormalizedScalarField k B b.scalar m.scalar) (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV m.domain (Ren227.renormalizedScalarField k B b.scalar m.scalar) (-ε) i (u,V) ≤ V^2*|u|^(2*((i:ℝ)+1)*w)) ∧
      (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
        |((partialV m.domain)^[i+1] m.radius) (u,V)-((partialV B)^[i+1] b.radius) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+2)*w+1) ∧
        |((partialV m.domain)^[i] (fun p => Real.log (m.lapse p))) (u,V)-
          ((partialV B)^[i] (fun p => Real.log (b.lapse p))) (u,0)| ≤ Cw*V*|u|^(((i:ℝ)+1)*w) ∧
        exteriorFluxU m.domain (Ren227.renormalizedScalarField k B b.scalar m.scalar) (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        exteriorEnergyV m.domain (Ren227.renormalizedScalarField k B b.scalar m.scalar) (-ε) i (u,V) ≤ Cw*V^2*|u|^(2*((i:ℝ)+1)*w) ∧
        |Cm232.renormalizedForcing {v | (v,V) ∈ m.domain} m.domain m.radius (Ren227.renormalizedScalarField k B b.scalar m.scalar) i (u,V)| ≤
          Cw*V*|u|^(((i:ℝ)+2)*w-1))) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
        |partialV m.domain m.radius (u,V)-(κ/2)*|u|^(w+1)| ≤
          C_PA*|u|^(w+1)*|u|^(2-Elem.b0alpha n) ∧
        |m.radius (u,V)+u/2| ≤ C_PA*|u|^(w+1) ∧
        |u|/4 ≤ m.radius (u,V) ∧ m.radius (u,V) ≤ |u| ∧
        (∀ i ≤ k-1,
          |((partialV m.domain)^[i+1] m.radius) (u,V)| ≤
            C_PA*|u|^(((i:ℝ)+1)*w+1) ∧
          |((partialV m.domain)^[i] m.radius) (u,V)-((partialV B)^[i] b.radius) (u,0)| ≤
            C_PA*V*|u|^(((i:ℝ)+1)*w+1)) ∧
        (C_PA⁻¹*|u|^(w-1) ≤ m.lapse (u,V) ∧
          m.lapse (u,V) ≤ C_PA*|u|^(w-1)) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ k-1 →
          |((partialV m.domain)^[j] (fun p => Real.log (m.lapse p))) (u,V)| ≤
            C_PA*|u|^((j:ℝ)*w)) ∧
        |partialU m.domain m.radius (u,V)+1/2| ≤ C_PA*|u|^w ∧
        (∀ i ≤ k-1,
          |partialU m.domain ((partialV m.domain)^[i] m.radius) (u,V)-
            partialU B ((partialV B)^[i] b.radius) (u,0)| ≤ C_PA*V*|u|^(((i:ℝ)+1)*w)) ∧
        (∀ i ≤ k-1,
          |Cm232.renormalizedForcing {v | (v,V) ∈ m.domain} m.domain m.radius
            (Ren227.renormalizedScalarField k B b.scalar m.scalar) i (u,V)| ≤
              C_PA*V*|u|^(((i:ℝ)+1)*w+δ₁-1))) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |((partialV m.domain)^[i] m.scalar) (u,V)-((partialV B)^[i] b.scalar) (u,0)| ≤
        Clow*V*|u|^(((i:ℝ)+1)*w)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T, ∀ i ≤ k-1,
      |partialU m.domain ((partialV m.domain)^[i] m.scalar) (u,V)-
        partialU B ((partialV B)^[i] b.scalar) (u,0)| ≤ Cdu*V*|u|^(((i:ℝ)+1)*w-1)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |2*Cm232.mixedV {v | (v,V) ∈ m.domain} m.domain k m.scalar (u,V)+
        partialU m.domain m.radius (u,V)/m.radius (u,V)*((partialV m.domain)^[k] m.scalar) (u,V)| ≤ Ctop*|u|^((k:ℝ)*w-1) ∧
      |((partialV m.domain)^[k] m.scalar) (u,V)| ≤ Ctop*|u|^((k:ℝ)*w)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |((partialV m.domain)^[k] (fun p => Real.log (m.lapse p))) (u,V)| ≤ (2*Clapse)*|u|^((k:ℝ)*w)) ∧
    (∀ u ∈ Icc uIn (-ε), ∀ V ∈ Icc 0 T,
      |((partialV m.domain)^[k+1] m.radius) (u,V)| ≤ Cr*|u|^(((k:ℝ)+1)*w+1)) := by
  obtain ⟨Cw,hCw,hclosures⟩ :=
    ExtOwnerA.mainPropositionAuxiliaryExteriorRegion_bootstrapClosure
      n k hn hk Λ κ C_H hΛ hκ hCH
  obtain ⟨Uc,Vc,hUc,hUc1,hVc,hVc1,hclosure⟩ := hclosures δ₁ δ₂ hδ₁ hδ₁₂ hδ₂
  obtain ⟨Clow,Cdu,Ctop,Clapse,Cr,Ut,hlow,hdu,htop,hlapse,hr,hUt,hUt1,hpoint⟩ :=
    auxiliary_pointwise_of_bootstrap n k hn hk Λ κ C_H Cw hΛ hκ hCH
  obtain ⟨Us,Vs,hUs,_hUs1,_hUcap,hVs,_hVs1,_hVcap,hsmall⟩ :=
    P5a288.mainPropositionAuxiliaryExteriorRegion_smallnessChoice
      (Elem.b0c n^2+1) δ₁ δ₂ 1 1 1 1 1 1
      (by linarith) hδ₁₂ hδ₂ (by norm_num) (by norm_num) zero_lt_one zero_lt_one
  have hsChoice : 0 < Us ∧ 0 < Vs ∧
      ∀ x V : ℝ, 0 < x → x ≤ Us → 0 < V → V ≤ Vs →
        1*V*x^(2*δ₁) ≤ 1/2 ∧ 1*V*x^δ₁ ≤ 1/2 ∧
        1*x^(Elem.b0c n^2+1-δ₂) ≤ 1/2 ∧ 1*x^(δ₂-δ₁) ≤ 1/2 :=
    ⟨hUs,hVs,fun x V hx hxU hV hVV => hsmall x V hx hxU hV.le hVV⟩
  obtain ⟨A,Up,Vp,hA,hUp,hUp1,hVp,hVp1,hest⟩ :=
    P5a288.auxiliaryExteriorEstimates_of_inputs n k hn hk Λ κ C_H hΛ hκ hCH
      Cw Clow Cdu Ctop (2*Clapse) Cr δ₁ δ₂ 1 1 1 1 Us Vs hδ₁ hδ₁₂ hδ₂ hsChoice
  obtain ⟨Ud,hUd,_hUd1,hdata⟩ := Data223.dataOnV0Ext_of_smallBackground n k hn hk κ C_H hκ hCH
  let U := min Uc (min Ut (min Up Ud))
  let Vstar := min Vc Vp
  refine ⟨Cw,Clow,Cdu,Ctop,Clapse,Cr,A,U,Vstar,hCw,hlow,hdu,htop,hlapse,hr,hA,
    lt_min hUc (lt_min hUt (lt_min hUp hUd)),
    (min_le_left _ _).trans hUc1,lt_min hVc hVp,(min_le_left _ _).trans hVc1,?_⟩
  intro uIn ε T S hε hεin huIn hT hTV hS b
  dsimp only
  have huC : |uIn| ≤ Uc := huIn.trans (min_le_left _ _)
  have huT : |uIn| ≤ Ut := huIn.trans ((min_le_right _ _).trans (min_le_left _ _))
  have huP : |uIn| ≤ Up := huIn.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have huD : |uIn| ≤ Ud := huIn.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hTVc : T ≤ Vc := hTV.trans (min_le_left _ _)
  have hTVp : T ≤ Vp := hTV.trans (min_le_right _ _)
  have hT1 : T ≤ 1 := hTVc.trans hVc1
  let B := Icc uIn (-ε) ×ˢ Icc (-S) 0
  have hab : uIn < -ε := by linarith
  have huIn0 : uIn < 0 := by linarith
  have he (j : ℕ) (hj : j ≤ k) : Data223.backgroundJet S ε b.scalar j =
      ((partialV B)^[j] b.scalar) (-ε,0) :=
    Data223.backgroundJet_eq_partialV hab hS b.solution.2.1 b.solution.2.2.2.2.1 hj
  have hel (j : ℕ) (hj : j ≤ k) : Data223.backgroundJet S ε (fun p => Real.log (b.lapse p)) j =
      ((partialV B)^[j] (fun p => Real.log (b.lapse p))) (-ε,0) :=
    Data223.backgroundJet_eq_partialV hab hS b.solution.2.1
      (b.solution.2.2.1.log (fun p hp => (b.solution.2.2.2.2.2.1 p hp).ne')) hj
  have her : Data223.backgroundJet S ε b.radius 1 = partialV B b.radius (-ε,0) := by
    simpa only [Function.iterate_one] using Data223.backgroundJet_eq_partialV
      (j := 1) hab hS b.solution.2.1 b.solution.2.2.2.1 (by omega)
  have hcorner : (-ε) ∈ Icc uIn (-ε) := ⟨hab.le,le_rfl⟩
  obtain ⟨y,m,hm⟩ := hdata uIn (by simpa only [abs_of_neg huIn0] using huD)
    ε hε hεin T hT hT1 S hS Λ b.lapse b.radius b.scalar b.solution
    (fun u hu => by simpa only [abs_of_neg (by linarith [hu.2] : u < 0)] using b.radiusValue u hu)
    (by simpa only [her,abs_neg,abs_of_pos hε] using b.radiusV (-ε) hcorner)
    (fun j hj hjk => by rw [hel j hjk]; simpa only [abs_neg,abs_of_pos hε] using b.logLapseJets (-ε) hcorner j hj hjk)
    (fun j hj hjk => by rw [he j hjk]; simpa only [abs_neg,abs_of_pos hε] using b.scalarJets (-ε) hcorner j hj hjk)
  rcases hm with ⟨_,_,_,_,hy,hy0,hy1,_,_,_,_,_,hmax,_⟩
  have hc := hclosure uIn ε T S hε hεin huC hT hTVc hS b y hy hy0 hy1 m hmax
  have hp := hpoint uIn ε T S δ₁ δ₂ hε hεin huT hT hT1 hS
    hδ₁ hδ₁₂ hδ₂ b y hy hy0 hy1 m hc
  refine ⟨y,m,hy,hy0,hy1,?_⟩
  apply hest uIn ε T S hε hεin huP hT hTVp hS b y hy hy0 hy1 m hc
  · refine ⟨hc.1,m.solution.2.2.2.2.1.mono hc.1,
      (m.solution.2.2.1.log (fun p hp => (m.solution.2.2.2.2.2.1 p hp).ne')).mono hc.1,
      m.solution.2.2.2.1.mono hc.1⟩
  · exact hp.1
  · exact hp.2.1
  · intro u hu V hV
    have hD : m.domain = Icc uIn (-ε) ×ˢ Icc 0 T := subset_antisymm m.sub hc.1
    have hslice : {v | (v,V) ∈ m.domain} = Icc uIn (-ε) := by
      ext v
      simp only [hD,mem_ofPred_eq,mem_prod,and_iff_left hV]
    rw [hslice]
    exact hp.2.2.1 u hu V hV
  · intro u hu V hV
    exact (hp.2.2.2.1 u hu V hV).2.2.2
  · exact hp.2.2.2.2

end CriticalCollapse.ExtOwnerB
