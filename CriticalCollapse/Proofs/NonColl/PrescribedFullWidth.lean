module

public import CriticalCollapse.Proofs.NonColl.ConeRayIdentification
public import CriticalCollapse.Proofs.NonColl.FullExistence
public import CriticalCollapse.Proofs.NonColl.PhysicalInterfaceJets
public import CriticalCollapse.Proofs.NonColl.WholeConeRegionGeometry

@[expose] public section

namespace CriticalCollapse.NonColl

open Set B0 BnChainA CentreExt Geom LocRi191 Gcc258 NCData

/-- Graph node P:main-noncollapsing-proposition#existence-single-solution
(BNASM-CLOSE §6.1). The maximal development of the prescribed full cone
fills the physical four-region union once the two BNASM-B2 lapse bounds
hold in its chart. This extends the very same maximal solution from
Definition 6.2. Its closed-side jets agree at the two strip interfaces. -/
theorem mainNoncollapsingProposition_prescribedFullWidth_of_inputs
    {n : ℕ} (hn : 1 ≤ n) {a t V₀ Λ c ε VC oldCut : ℝ}
    {K J : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ}
    {Ωbg rbg φbg : ℝ × ℝ → ℝ}
    (hat : a < t) (ht : t < 0) (hV₀ : 0 < V₀) (hΛ : Λ < 0)
    (hc : c ≠ 0) (hε : 0 < ε) (hε₁ : ε < 1)
    (hLC : b0Vchart n t < VC) (htb : t < K VC)
    (hb : K VC < 0) (hbX : K VC ≤ K V₀)
    (hK : ∀ V, HasDerivAt K (J V) V ∧ 0 < J V)
    (hKe : EqOn K (GammaCe.inverseOutgoingChart n) (Icc (b0Vchart n t) VC))
    (hcut : oldCut ∈ Icc 0 V₀)
    (hSmall : |a| < (curveCoeffEps c Λ ε) ^ (-(1 / ((cEps c ε)^2 + 1))))
    (hs : ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centreTriangle a (K VC)) Ωbg rbg φbg)
    (hcs : HasCenterData (centreTriangle a (K VC)) (phiCenterLog c) Ωbg rbg φbg)
    (hXL : ContDiffOn ℝ 3 XL (Icc t (K V₀)))
    (hrXL : ContDiffOn ℝ 4 (fun v => (XL v).1) (Icc t (K V₀)))
    (hRay : ∀ v ∈ Icc t (K V₀), GtCore148.edgeRay (Icc t (K V₀)) XL v = 0)
    (hCone : ∀ v ∈ Icc t (K V₀), 0 < derivWithin (fun ξ => (XL ξ).1) (Icc t (K V₀)) v)
    (hR : EqOn (fun v => (XL v).1) (fun v => rbg (t,v)) (Icc t (K VC)))
    (hP : EqOn (fun v => (XL v).2.2) (fun v => (1-ε)*φbg (t,v)) (Icc t (K VC)))
    (hL₀ : (XL t).2.1 = 0)
    (hBNASMB2 :
      ∀ m : BackwardDevelopment 3 Λ (kM a t (K V₀)) (dataM a t (K V₀))
        centerLine (phiCenterLog ((1-ε)*c))
        (fun p => Real.exp (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).2.1)
        (fun p => (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).1)
        (fun p => (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).2.2),
      IsMaximalBackwardDevelopment m →
      ∀ δc aN : ℝ, 0 < δc → 0 < aN →
        mixedCollar a t (K V₀) δc aN ⊆ m.domain →
        ∃ M : ℝ,
          (∀ p ∈ (m.domain ∩ kM a t (K oldCut)) \
            mixedCollar a t (K V₀) (δc/4) (aN/2), m.lapse p ≤ M) ∧
          (∀ p ∈ (m.domain ∩ (Icc a t ×ˢ Icc (K 0) (K V₀))) \
            mixedCollar a t (K V₀) (δc/4) (aN/2), m.lapse p ≤ M))
    (d : BackwardDevelopment 3 Λ (kM a t (K V₀)) (dataM a t (K V₀))
      centerLine (phiCenterLog ((1-ε)*c))
      (fun p => Real.exp (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).2.1)
      (fun p => (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).1)
      (fun p => (mixedDatum t (phiCenterLog ((1-ε)*c)) XL p).2.2))
    (hMax : IsMaximalBackwardDevelopment d) :
    let F := fun v : ℝ => if v ≤ t then v else K (b0Vchart n v)
    let cut := vCurveEps c Λ ε t
    let L := (fun p : ℝ × ℝ => (p.1,F p.2)) ''
      (regionIIEps a t c Λ ε ∩ {p | p.2 ≤ cut})
    let M := (fun p : ℝ × ℝ => (p.1,F p.2)) ''
      (regionIIEps a t c Λ ε ∩ {p | cut ≤ p.2})
    let R := (fun p : ℝ × ℝ => (p.1,K p.2)) '' regionExtEps a t V₀
    d.domain = kM a t (K V₀) ∧
    d.domain = (fun p : ℝ × ℝ => (p.1,F p.2)) '' regionIEps a t c Λ ε ∪ L ∪ M ∪ R ∧
    ContDiffOn ℝ 3 d.lapse d.domain ∧ ContDiffOn ℝ 4 d.radius d.domain ∧
    ContDiffOn ℝ 3 d.scalar d.domain ∧
    (∀ i j, i+j ≤ 3 → ∀ u ∈ Icc a t,
      ((partialU L)^[i] ((partialV L)^[j] d.lapse)) (u,F cut) =
        ((partialU M)^[i] ((partialV M)^[j] d.lapse)) (u,F cut) ∧
      ((partialU M)^[i] ((partialV M)^[j] d.lapse)) (u,K 0) =
        ((partialU R)^[i] ((partialV R)^[j] d.lapse)) (u,K 0)) ∧
    (∀ i j, i+j ≤ 4 → ∀ u ∈ Icc a t,
      ((partialU L)^[i] ((partialV L)^[j] d.radius)) (u,F cut) =
        ((partialU M)^[i] ((partialV M)^[j] d.radius)) (u,F cut) ∧
      ((partialU M)^[i] ((partialV M)^[j] d.radius)) (u,K 0) =
        ((partialU R)^[i] ((partialV R)^[j] d.radius)) (u,K 0)) ∧
    (∀ i j, i+j ≤ 3 → ∀ u ∈ Icc a t,
      ((partialU L)^[i] ((partialV L)^[j] d.scalar)) (u,F cut) =
        ((partialU M)^[i] ((partialV M)^[j] d.scalar)) (u,F cut) ∧
      ((partialU M)^[i] ((partialV M)^[j] d.scalar)) (u,K 0) =
        ((partialU R)^[i] ((partialV R)^[j] d.scalar)) (u,K 0)) := by
  intro F cut L M R
  have hsmallInterval : Icc t (K VC) ⊆ Icc t (K V₀) := Icc_subset_Icc le_rfl hbX
  have hSlope (v : ℝ) (hv : v ∈ Icc t (K VC)) :
      0 < derivWithin (fun ξ => rbg (t,ξ)) (Icc t (K VC)) v := by
    rw [← derivWithin_congr hR (hR hv),
      derivWithin_subset hsmallInterval (uniqueDiffOn_Icc htb v hv)
        (hrXL.differentiableOn (by norm_num) v (hsmallInterval hv))]
    exact hCone v (hsmallInterval hv)
  obtain ⟨w,hw,hwp,hw₀,hODE,hInterior⟩ :=
    nonCollapsingDataDefinition_coneRayIdentification htb hbX hXL hrXL hRay hSlope hR hP hL₀
  obtain ⟨hVertex,hCorner⟩ := nonCollapsingDataDefinition_sourceConeCorner
    hat htb hb hΛ hc hε (by linarith) hs hcs hw hwp hw₀ hODE hbX hrXL hInterior
  have hStrict : StrictMono K := strictMono_of_deriv_pos fun v => by
    rw [(hK v).1.deriv]
    exact (hK v).2
  have hcover : kM a t (K V₀) ⊆ kM a t (K oldCut) ∪ (Icc a t ×ˢ Icc (K 0) (K V₀)) := by
    intro p hp
    rcases le_total p.2 (K 0) with h | h
    · exact Or.inl ⟨hp.1,hp.2.1,hp.2.2.1,h.trans (hStrict.monotone hcut.1)⟩
    · exact Or.inr ⟨⟨hp.1,hp.2.1⟩,h,hp.2.2.2⟩
  obtain ⟨m,_,hm,_,_,_,_,hEvery⟩ :=
    mainNoncollapsingProposition_fullMixedExistence_of_inputs hΛ hat ht (htb.trans_le hbX)
      hXL hrXL hRay hVertex hCone hCorner hcover hBNASMB2
  obtain ⟨hSub,hΩ,hr,hφ⟩ := hEvery d
  have hfull : d.domain = kM a t (K V₀) := (hMax m hSub hΩ.symm hr.symm hφ.symm).symm.trans hm
  have hce : cEps c ε ≠ 0 := mul_ne_zero (sub_pos.mpr hε₁).ne' hc
  have hKt : K (b0Vchart n t) = t := by
    calc
      _ = GammaCe.inverseOutgoingChart n (b0Vchart n t) := hKe ⟨le_rfl,hLC.le⟩
      _ = t := BnChainA.bnc01_power_inverse hn ht
  have hcont : Continuous K :=
    continuous_iff_continuousAt.mpr fun v => (hK v).1.continuousAt
  have hUnion := mainNoncollapsingProposition_wholeConeRegionGeometry
    hn hat.le ht hV₀.le hΛ hce hSmall hcont.continuousOn (hStrict.monotone.monotoneOn _) hKt
  have hΩreg : ContDiffOn ℝ 3 d.lapse d.domain := d.solution.2.2.1
  have hrreg : ContDiffOn ℝ 4 d.radius d.domain := d.solution.2.2.2.1
  have hφreg : ContDiffOn ℝ 3 d.scalar d.domain := d.solution.2.2.2.2.1
  have hDomain : kM a t (K V₀) ⊆ d.domain := hfull.symm.subset
  refine ⟨hfull,hfull.trans hUnion,hΩreg,hrreg,hφreg,?_,?_,?_⟩
  · exact mainNoncollapsingProposition_wholeConeInterfaceJets hn hat ht hV₀ hΛ hce hSmall
      hLC hK hKe (k := 3) (hΩreg.mono hDomain)
  · exact mainNoncollapsingProposition_wholeConeInterfaceJets hn hat ht hV₀ hΛ hce hSmall
      hLC hK hKe (k := 4) (hrreg.mono hDomain)
  · exact mainNoncollapsingProposition_wholeConeInterfaceJets hn hat ht hV₀ hΛ hce hSmall
      hLC hK hKe (k := 3) (hφreg.mono hDomain)

end CriticalCollapse.NonColl
