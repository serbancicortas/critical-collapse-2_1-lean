module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.AttainedExistence
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.DevelopmentMatching
import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.Geometry
import CriticalCollapse.Proofs.RrChainA.ClippedClosure

@[expose] public section
namespace CriticalCollapse.Cond

open Set B0 B0x287 Elem Geom NCData RrChainC Rrx294 FirstStripCorrected

/-- Uniform structural bounds, the ambient domain, and the outgoing slope for
the solution prescribed on the union of Region I and the first strip. -/
theorem firstStrip_prescribedGeometry (existence : Skel.RIIE1_E) {n : ℕ} (hn : 4 ≤ n)
    {Λ : ℝ} (hΛ : Λ < 0) :
    let c := b0c n
    ∃ B > 0, ∃ U > 0, ∃ E > 0, ∀ a ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb,
      IsDoubleNullSolution 3 Λ (b0P n a V₀) Ωb rb φb →
      HasCenterData (b0D a) (phiCenterLog c) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
      ∀ ε ∈ Ioo (0:ℝ) (min E (eps1 a)),
      let t := uEps ε
      let w := epsilonSeam c Λ ε
      let d := cEps c ε
      let I := regionIEps a t c Λ ε
      let S := firstStrip c Λ a ε
      let D := I ∪ S
      a < t ∧ t < w ∧ w < 0 ∧ D = kM a t w ∧ D ⊆ b0D a ∧
      regionIEpsSet c Λ a ε = I ∧ regionIIEpsS1Set c Λ a ε = S ∧
      ∀ O r f : ℝ × ℝ → ℝ, IsDoubleNullSolution 3 Λ D O r f →
        HasCenterData D (phiCenterLog d) O r f →
        (∀ v, (t,v) ∈ I → r (t,v) = rb (toUV n (t,v)) ∧ f (t,v) = (1-ε)*φb (toUV n (t,v))) →
        HasCenterData I (phiCenterLog d) O r f ∧
        (∀ v, (t,v) ∈ D → r (t,v) = rb (toUV n (t,v)) ∧ f (t,v) = (1-ε)*φb (toUV n (t,v))) ∧
        (∀ p ∈ D, 0 < partialV D r p) ∧
        ∀ p ∈ S, B⁻¹*|p.1| ≤ r p ∧ r p ≤ B*|p.1| ∧ |Gt36.bondiGammabar D r p| ≤ B ∧
          B⁻¹*(|p.2|^(d^2)*|p.1|^(-d^2)+|p.1|^2)⁻¹ ≤ Model2.renormLapse D O r p := by
  intro c
  obtain ⟨Ub,hUb,Eb,hEb,B,hB,H⟩ := firstStrip_correctedBasicEstimates_of_riiE1E existence n hn Λ hΛ
  obtain ⟨Ug,hUg,G⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  refine ⟨B,hB,min Ub Ug,lt_min hUb hUg.1,min Eb (1/16),lt_min hEb (by norm_num),?_⟩
  intro a ha V₀ hV Ωb rb φb hs hc ε he t w d I S D
  have cut {Z : ℝ} (hz : min Eb (1/16) ≤ Z) : ε ∈ Ioo 0 (min Z (eps1 a)) :=
    ⟨he.1,he.2.trans_le (min_le_min hz le_rfl)⟩
  have ce := cut (min_le_right _ _)
  have e16 := ce.2.trans_le (min_le_left _ _)
  obtain ⟨ht,width,_⟩ := G c (b0c_sq_eq n hn) a ⟨(neg_le_neg (min_le_right _ _)).trans ha.1,ha.2⟩ ε ce
  have hd : d ≠ 0 := mul_ne_zero (by linarith only [e16] : 1-ε ≠ 0) (b0Par_c_pos n hn).ne'
  have hw : w < 0 := vCurveEps_neg c Λ ε t hΛ hd (uEps_neg he.1)
  have htw : t < w := width t ⟨ht.le,le_rfl⟩
  have hI := frozenRegionIEps_eq c Λ a ε
  have hS := firstStrip_frozenCarrier c Λ a ε
    (by simpa only [epsilonSeam,Eps290.vCurveEps_eq_vCurve,cEps,uEpsVal,uEps,w,t] using hw)
  have hD : regionIEpsSet c Λ a ε ∪ regionIIEpsS1Set c Λ a ε = D := congrArg₂ (· ∪ ·) hI hS
  have dom := firstStrip_frozenMixedDomain (uIn := a) hΛ (b0Par_c_pos n hn)
    (show ε ∈ Ioo 0 1 from ⟨he.1,by linarith only [e16]⟩)
    (by simpa only [Eps290.vCurveEps_eq_vCurve,cEps,uEpsVal,uEps] using fun u hu => (width u hu).le)
  have hK : D = kM a t w := hD.symm.trans (by
    simpa only [w,t,epsilonSeam,Eps290.vCurveEps_eq_vCurve,cEps,uEpsVal,uEps] using dom.1)
  have hDB : D ⊆ b0D a := by
    intro p hp
    have hm : p ∈ kM a t w := hK ▸ hp
    exact ⟨hm.1,hm.2.2.1,hm.2.2.2.trans_lt hw⟩
  refine ⟨ht,htw,hw,hK,hDB,hI,hS,?_⟩
  intro O r f hsol hcen htr
  have traceD (v : ℝ) (hv : (t,v) ∈ D) := htr v
    (show (t,v) ∈ I from ⟨ht.le,le_rfl,(hDB hv).2.1,(show (t,v) ∈ kM a t w from hK ▸ hv).2.2.2⟩)
  have hUD : UniqueDiffOn ℝ I := by
    apply RrChainA.r63b3_regionIEps_uniqueDiff ht (uEps_neg he.1) hΛ hd
    have gap := width a ⟨le_rfl,ht.le⟩
    rw [RrChainA.rrP_curveFormula hd] at gap
    apply (mul_lt_mul_iff_left₀ (abs_pos.mpr ha.2.ne)).mp
    rw [one_mul,mul_assoc,← Real.rpow_add_one (abs_ne_zero.mpr ha.2.ne),
      show (cEps c ε)^2+1+1 = (cEps c ε)^2+2 by ring]
    simpa only [abs_of_neg ha.2,neg_neg] using neg_lt_neg gap
  obtain ⟨_,_,HB⟩ := H a ⟨(neg_le_neg (min_le_left _ _)).trans ha.1,ha.2⟩
  obtain ⟨Ω',r',f',L,R,Φ,_,hsol',hcen',htr',hpos',_,read,_,bd,bc,bar,_⟩ :=
    HB V₀ hV Ωb rb φb hs hc ε (cut (min_le_left _ _))
  rw [hD] at hsol' hcen' htr' hpos' bd bar
  rw [hS] at read bd bc bar
  obtain ⟨eO,er,ef⟩ := firstStrip_mixedSolution_eq hΛ ht htw hK hsol hsol' hcen hcen'
    (fun v hv => ⟨(traceD v hv).1.trans (htr' v hv).1.symm,(traceD v hv).2.trans (htr' v hv).2.symm⟩) hpos'
  refine ⟨LocRi191.hasCenterData_restrict (LocRi191.gtContU_solution_two hsol) hcen subset_union_left hUD,
    traceD,fun p hp => (Calc.partialV_congr er hp).symm ▸ hpos' p hp,?_⟩
  intro p hp
  have hpD : p ∈ D := Or.inr hp
  have z := bc (p.1,coordVEpsMap c ε p.2) ⟨p,hp,rfl⟩
  have val := (read p hp).1.trans (er hpD).symm
  refine ⟨val ▸ z.1,val ▸ z.2.1,?_,?_⟩
  · change |(-2:ℝ)*partialU D r p| ≤ B
    rw [Calc.partialU_congr er hpD]
    exact (bar p hp).1
  · change _ ≤ O p / partialV D r p
    rw [eO hpD,Calc.partialV_congr er hpD]
    exact (bd p hp).2.2.1

end CriticalCollapse.Cond
