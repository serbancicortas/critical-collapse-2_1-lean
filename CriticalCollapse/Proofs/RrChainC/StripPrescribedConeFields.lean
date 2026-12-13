module

public import CriticalCollapse.Proofs.RrChainC.StripExteriorFields
public import CriticalCollapse.Proofs.RrChainC.StripInteriorFields
public import CriticalCollapse.Proofs.RrChainC.StripLinkedCone
public import CriticalCollapse.Proofs.B0ChainB.PaperChart
public import CriticalCollapse.Proofs.LocRi191.Radius

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set B0 B0x287 BnChainA GammaCe Gcc258 Geom LocRi191

/-- STRIP2-B (Definition 6.1, STRIP2-CLOSE §§2.1–2.2 and §2.10).
Build the linked interior and exterior cone carriers on the same
prescribed mixed development. The chart identities preserve both the
incoming fields before the seam and the physical outgoing data. -/
theorem strip2B_prescribedConeFields {n : ℕ} (hn : 4 ≤ n)
    {Λ eps uIn t v vStar V0 : ℝ} (hΛ : Λ ≤ 0) (hu : uIn < t) (htv : t < v)
    (hv : v < vStar) (hStar : vStar < 0) (hV0 : 0 < V0)
    {Ωb rb φb : ℝ × ℝ → ℝ} {aBg : ℝ → ℝ}
    (hBg : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb)
    (hCenter : HasCenterData (b0D uIn) aBg (paperLapse n Ωb)
      (fun p => rb (toUV n p)) (fun p => φb (toUV n p)))
    (a O G R P : ℝ → ℝ) (hO : O t = 1)
    (hG : ∀ w ∈ Ico (b0VGamma n t) 0,
      G w = 2*(n : ℝ)*|w|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n w))
    (hRP : ∀ w ∈ Icc (b0VGamma n t) V0, R w = rb (t,w) ∧ P w = (1-eps)*φb (t,w))
    (hRv : ∀ w ∈ Icc (b0Vchart n v) V0,
      0 < derivWithin (fun x => rb (t,x)) (Icc (b0Vchart n v) V0) w) :
    let V := b0Vchart n v
    let H := bnc01CommonCoordinate n vStar
    let F := Function.invFunOn H (Icc (b0VGamma n t) V0)
    let X := H V0
    let XL := fun x => (R (F x), Real.log (derivWithin F (Icc t X) x * G (F x)), P (F x))
    ∀ (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
      (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2)),
    ∃ (I : NonCollapsingInteriorData t eps Λ) (E : NonCollapsingExteriorData I v V V0),
      I.domain = b0D uIn ∧ I.OmegaSq = paperLapse n Ωb ∧
      I.radius = (fun p => rb (toUV n p)) ∧ I.phi = (fun p => φb (toUV n p)) ∧
      E.domain = b0P n uIn V0 ∧ E.OmegaSq = Ωb ∧ E.radius = rb ∧ E.phi = φb ∧
      (∀ p ∈ d.domain, p.2 ≤ v → p ∈ I.domainEps ∧ I.OmegaEpsSq p = d.lapse p ∧
        I.radiusEps p = d.radius p ∧ I.phiEps p = d.scalar p) ∧
      ∀ w ∈ Icc V 0,
        E.OmegaEpsSq (t,w) = d.lapse (t,H w)*derivWithin H (Icc V 0) w ∧
        E.radiusEps (t,w) = d.radius (t,H w) ∧ E.phiEps (t,w) = d.scalar (t,H w) := by
  intro V H F X XL d
  have hn1 : 1 ≤ n := by omega
  have hv0 := hv.trans hStar
  have ht0 := htv.trans hv0
  have hV : V < 0 := b0Vchart_neg hv0
  have hPaper := (B0ChainB.paperChart_solutionAndPartialV hn (hu.trans ht0) hV0 hBg).1
  have hRInt (w : ℝ) (hw : w ∈ Ico t 0) :
      0 < partialV (b0D uIn) (fun p => rb (toUV n p)) (t,w) := by
    have hSeg (x : ℝ) (hx : x ∈ Icc t w) : (x,w) ∈ b0D uIn :=
      ⟨hu.le.trans hx.1,hx.2,hw.2⟩
    exact (show (0 : ℝ) < 1/2 by norm_num).trans_le
      (improveA3_partialV_lower (gtContU_solution_two hPaper) hΛ hw.1 hSeg
        (fun x hx => (hCenter.1 _ (hSeg x hx)).1)
        (hCenter.2 (w,w) (hSeg w ⟨hw.1,le_rfl⟩) rfl).1)
  have hRPInt (w : ℝ) (hw : w ∈ Ico t 0) :
      R (b0Vchart n w) = rb (toUV n (t,w)) ∧
        P (b0Vchart n w) = (1-eps)*φb (toUV n (t,w)) :=
    hRP _ ⟨(b0Vchart_le_iff hn1 ht0 hw.2).2 hw.1,(b0Vchart_neg hw.2).le.trans hV0.le⟩
  obtain ⟨I,hID,hIΩ,hIR,hIP,hInt,_⟩ :=
    strip2B_interiorFields hn hu htv hv hStar hV0.le hPaper hCenter hRInt a O G R P hO hG hRPInt d
  obtain ⟨E,hED,hEΩ,hER,hEP,hExt⟩ :=
    strip2B_exteriorFields hn1 hu htv hv.le hStar hV0.le hBg a G R P hRP hRv d
  have hVv : H V = v := bnc01_common_centre hn1 hStar hv.le
  have hTop : v ≤ X := hVv ▸ (bnc01_common_smooth hn1 hStar).2.1.monotone (hV.le.trans hV0.le)
  have hp : (t,v) ∈ d.domain := d.contains (Or.inr ⟨rfl,htv.le,hTop⟩)
  have hIntSeam := (hInt (t,v) hp le_rfl).2.1
  have hExtSeam := (hExt (t,V)).2.2
  have hRad (w : ℝ) (_hw : w ∈ Icc V V0) (hw0 : w < 0) :
      E.radius (t,w) = I.radius (t,inverseOutgoingChart n w) := by
    rw [hER,hIR,inverseOutgoingChart_eq_b0vOfV]
    change rb (t,w) = rb (t,b0Vchart n (b0vOfV n w))
    rw [b0Vchart_b0vOfV hn1 hw0]
  have hBgSeam : E.OmegaSq (t,V) = outgoingJacobian n V * I.OmegaSq (t,v) := by
    rw [hEΩ,hIΩ,outgoingJacobian_sourceFormula n hV,
      Nat.cast_sub (by omega : 1 ≤ 2*n),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    change Ωb (t,V) = (2*(n : ℝ)*|V|^(2*(n : ℝ)-1)) *
      (Ωb (t,V)/(2*(n : ℝ)*|V|^(2*(n : ℝ)-1)))
    have hnR : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hJ : (2*(n : ℝ)*|V|^(2*(n : ℝ)-1)) ≠ 0 :=
      (mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hV.ne) _)).ne'
    simpa only [mul_div_assoc] using (mul_div_cancel_left₀ (Ωb (t,V)) hJ).symm
  obtain ⟨D,hD⟩ := strip2B_linkedCone hn1 htv hv hStar hV0.le I E hIntSeam hExtSeam hRad hBgSeam
  refine ⟨I,D,hID,hIΩ,hIR,hIP,?_,?_,?_,?_,hInt,?_⟩
  · exact (congrArg ExteriorSolutionFields.domain hD).trans hED
  · exact (congrArg ExteriorSolutionFields.OmegaSq hD).trans hEΩ
  · exact (congrArg ExteriorSolutionFields.radius hD).trans hER
  · exact (congrArg ExteriorSolutionFields.phi hD).trans hEP
  · intro w hw
    have hDer : derivWithin H (Icc V 0) w = derivWithin H (Icc V V0) w :=
      derivWithin_subset (Icc_subset_Icc le_rfl hV0.le) (uniqueDiffOn_Icc hV w hw)
        (((bnc01_common_smooth hn1 hStar).1.differentiable (by simp)) w).differentiableWithinAt
    change D.toExteriorSolutionFields.OmegaEpsSq (t,w) = _ ∧
      D.toExteriorSolutionFields.radiusEps (t,w) = _ ∧ D.toExteriorSolutionFields.phiEps (t,w) = _
    rw [hD,hDer]
    exact ⟨(hExt (t,w)).2.2,(hExt (t,w)).1,(hExt (t,w)).2.1⟩

end CriticalCollapse.RrChainC
