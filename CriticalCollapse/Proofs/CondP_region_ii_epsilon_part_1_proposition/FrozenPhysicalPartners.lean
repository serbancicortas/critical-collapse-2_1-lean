module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.PhysicalPartners
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.AttainedExistence
import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition.Geometry
import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry

@[expose] public section
namespace CriticalCollapse.Cond

open Set Elem B0 B0x287 NCData RrChainC Rrx294 FirstStripCorrected
set_option autoImplicit false

/-- The equal-radius existential at line 240 of the refrozen Proposition 6.4
holds on every first-strip solution with the prescribed data and positive
outgoing radius slope. The comparison point belongs to the physical chart. -/
theorem firstStrip_frozenPhysicalPartners (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0,
      ∀ Cbg Ω2 r φ Ω2V rV φV,
      IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
      ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
        let uEps := uEpsVal ε
        let cε := (1 - ε) * c
        let D_bg := regionI c Λ uIn ∪ CriticalCollapse.regionII c Λ uIn
        let RIε := regionIEpsSet c Λ uIn ε
        let S1 := regionIIEpsS1Set c Λ uIn ε
        let D1 := RIε ∪ S1
        ∀ Ω2ε rε φε : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 3 Λ D1 Ω2ε rε φε →
          HasCenterData D1 (phiCenterLog cε) Ω2ε rε φε →
          (∀ v : ℝ, (uEps, v) ∈ D1 → rε (uEps, v) = r (uEps, v) ∧
            φε (uEps, v) = (1 - ε) * φ (uEps, v)) →
          (∀ p ∈ D1, 0 < partialV D1 rε p) →
          (∀ v, (uIn, v) ∈ S1 → ∃ v', (uIn, v') ∈ D_bg ∧ rε (uIn, v) = r (uIn, v')) := by
  have hs := hcn.trans (b0c_sq_eq n hn).symm
  have prod : (c-b0c n)*(c+b0c n) = 0 := by nlinarith only [hs]
  have heq := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (add_pos hc (b0Par_c_pos n hn)).ne')
  subst c
  obtain ⟨UP,hUP,EP,hEP,partners⟩ := firstStrip_prescribedPhysicalPartners hn hΛ
  obtain ⟨UD,hUD,domain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  obtain ⟨UG,hUG,order⟩ := RiEps.epsilonRegion_uniform_order hn hΛ
  let U := min UP (min UD UG)
  refine ⟨U,lt_min hUP (lt_min hUD hUG.1),min EP (1/16),lt_min hEP (by norm_num),?_⟩
  intro uIn hu V₀ hV Cbg Ω r φ ΩV rV φV bg ε he t d DB I S D Oe re φe hSol hC hTr hpos
  have cone {Z : ℝ} (h : U ≤ Z) : uIn ∈ Ico (-Z) 0 := ⟨(neg_le_neg h).trans hu.1,hu.2⟩
  have width := (order _ hcn uIn (cone (by simp [U,min_le_iff])) ε
    ⟨he.1,he.2.trans_le (min_le_min_right _ (min_le_right _ _))⟩).2.1
  have hDB : regionI (b0c n) Λ uIn ∪ CriticalCollapse.regionII (b0c n) Λ uIn = b0D uIn := domain _ hcn uIn (cone (by simp [U,min_le_iff]))
  obtain ⟨full,hB,_,_,_,centre,paper,hVpos⟩ := firstStrip_fullConeBackground hn hΛ hu.2 hV bg hDB
  have hεhalf := he.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hneg := vCurveEps_neg (b0c n) Λ ε t hΛ (mul_ne_zero (by linarith only [hεhalf]) hc.ne') (uEps_neg he.1)
  have hS := firstStrip_frozenCarrier (b0c n) Λ uIn ε
    (by simpa only [Eps290.vCurveEps_eq_vCurve,cEps,t,uEpsVal,uEps] using hneg)
  have hI := frozenRegionIEps_eq (b0c n) Λ uIn ε
  have hD := congrArg₂ (· ∪ ·) hI hS
  change D = _ at hD
  have pull (v : ℝ) (hv : (t,v) ∈ D) : (t,v) ∈ b0D uIn := by
    rcases hv with hv | hv
    · exact ⟨hv.1,hv.2.2.1,hv.2.2.2.trans_lt (by
        simpa only [Eps290.vCurveEps_eq_vCurve,cEps,t,uEpsVal,uEps] using hneg)⟩
    · have heq := le_antisymm hv.2.2.2 hv.2.2.1
      change v = vCurve ((1-ε)*b0c n) Λ (uEpsVal ε) at heq
      have htS := width t ⟨hv.1,le_rfl⟩
      have htv : t ≤ v := by
        rw [heq]
        simpa only [t,d,Eps290.vCurveEps_eq_vCurve,cEps,uEpsVal,uEps] using htS.le
      exact ⟨hv.1,htv,hv.2.2.2.trans_lt (by
        simpa only [Eps290.vCurveEps_eq_vCurve,cEps,t,uEpsVal,uEps] using hneg)⟩
  have run := partners uIn ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
    V₀ hV _ _ _ (full ▸ hB) centre (full ▸ hVpos) ε
    ⟨he.1,he.2.trans_le (min_le_min_right _ (min_le_left _ _))⟩ Oe re φe
    (hD ▸ hSol) (hD ▸ hC) (fun v hv => by
      have hp := pull v (hD.symm ▸ hv)
      have tr := hTr v (hD.symm ▸ hv)
      exact ⟨tr.1.trans (paper _ hp).2.1.symm,
        tr.2.trans (congrArg ((1-ε)*·) (paper _ hp).2.2.symm)⟩) (hD ▸ hpos)
  intro v hv
  obtain ⟨v',hv',eq⟩ := run.2 v (hS ▸ hv)
  refine ⟨v',?_,eq.trans (paper _ hv').2.1⟩
  change (uIn,v') ∈ regionI (b0c n) Λ uIn ∪ CriticalCollapse.regionII (b0c n) Λ uIn
  rwa [hDB]

/-- The development attained by RIIE1-E has the physical partners in the corrected freeze. -/
theorem firstStrip_attainedPhysicalPartners (existence : Skel.RIIE1_E) (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0,
      ∀ Cbg Ω2 r φ Ω2V rV φV,
      IsSection3to5Background n c Λ uIn V₀ Cbg Ω2 r φ Ω2V rV φV →
      ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
        let uEps := uEpsVal ε
        let cε := (1 - ε) * c
        let D_bg := regionI c Λ uIn ∪ CriticalCollapse.regionII c Λ uIn
        let RIε := regionIEpsSet c Λ uIn ε
        let S1 := regionIIEpsS1Set c Λ uIn ε
        let D1 := RIε ∪ S1
        ∃ Ω2ε rε φε : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 3 Λ D1 Ω2ε rε φε ∧
          HasCenterData D1 (phiCenterLog cε) Ω2ε rε φε ∧
          (∀ v : ℝ, (uEps, v) ∈ D1 → rε (uEps, v) = r (uEps, v) ∧
            φε (uEps, v) = (1 - ε) * φ (uEps, v)) ∧
          (∀ p ∈ D1, 0 < partialV D1 rε p) ∧
          (∀ v, (uIn, v) ∈ S1 → ∃ v', (uIn, v') ∈ D_bg ∧ rε (uIn, v) = r (uIn, v')) := by
  obtain ⟨Ub,hUb,Eb,hEb,_,_,Basic⟩ := firstStrip_correctedFrozenBasicEstimates_of_riiE1E
    existence n hn c hc hcn Λ hΛ
  obtain ⟨Up,hUp,Ep,hEp,P⟩ := firstStrip_frozenPhysicalPartners n hn c hc hcn Λ hΛ
  refine ⟨min Ub Up,lt_min hUb hUp,min Eb Ep,lt_min hEb hEp,?_⟩
  intro a ha V₀ hV Cbg Ω r φ ΩV rV φV bg ε he t d DB I S D
  have cone {z : ℝ} (hz : min Ub Up ≤ z) : a ∈ Ico (-z) 0 := ⟨(neg_le_neg hz).trans ha.1,ha.2⟩
  have cut {z : ℝ} (hz : min Eb Ep ≤ z) : ε ∈ Ioo 0 (min z (eps1 a)) :=
    ⟨he.1,he.2.trans_le (min_le_min hz le_rfl)⟩
  obtain ⟨_,_,B⟩ := Basic a (cone (min_le_left _ _))
  obtain ⟨Oe,re,fe,_,_,_,_,sol,cen,tr,pos,_⟩ := B V₀ hV Cbg Ω r φ ΩV rV φV bg ε (cut (min_le_left _ _))
  exact ⟨Oe,re,fe,sol,cen,tr,pos,P a (cone (min_le_right _ _)) V₀ hV Cbg Ω r φ ΩV rV φV bg ε
    (cut (min_le_right _ _)) Oe re fe sol cen tr pos⟩

end CriticalCollapse.Cond
