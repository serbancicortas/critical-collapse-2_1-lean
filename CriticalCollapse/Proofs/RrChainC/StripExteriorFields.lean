module

public import CriticalCollapse.Proofs.RrChainC.StripMixedExteriorChart
public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate
public import CriticalCollapse.Proofs.GammaCe.GammaFormula

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set B0 BnChainA DoubleNull GammaCe Gcc258 Geom LocRi191

/-- STRIP2-B (STRIP2-CLOSE §§2.1–2.2, 2.10). The prescribed mixed
development supplies the actual exterior cone fields on a solution
domain, with the full closed outgoing edge and its original data. -/
theorem strip2B_exteriorFields {n : ℕ} (hn : 1 ≤ n)
    {Λ eps uIn t v vStar V0 : ℝ} (hu : uIn < t) (htv : t < v)
    (hv : v ≤ vStar) (hStar : vStar < 0) (hV0 : 0 ≤ V0)
    {Ωb rb φb : ℝ × ℝ → ℝ}
    (hBg : IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ωb rb φb)
    (a G R P : ℝ → ℝ)
    (hR : ∀ w ∈ Icc (b0VGamma n t) V0,
      R w = rb (t,w) ∧ P w = (1-eps)*φb (t,w))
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
    ∃ E : ExteriorSolutionFields t eps Λ V V0,
      E.domain = b0P n uIn V0 ∧ E.OmegaSq = Ωb ∧ E.radius = rb ∧ E.phi = φb ∧
      (∀ p, E.radiusEps p = d.radius (p.1,H p.2) ∧
        E.phiEps p = d.scalar (p.1,H p.2) ∧
        E.OmegaEpsSq p = d.lapse (p.1,H p.2)*derivWithin H (Icc V V0) p.2) := by
  intro V H F X XL d
  have hv0 := hv.trans_lt hStar
  have ht0 := htv.trans hv0
  have hV : V < V0 := (b0Vchart_neg hv0).trans_le hV0
  have hHV : H V = v := bnc01_common_centre hn hStar hv
  have hSeam : t < H V := hHV ▸ htv
  have hSub : Icc V V0 ⊆ Icc (b0VGamma n t) V0 :=
    Icc_subset_Icc ((b0Vchart_le_iff hn ht0 hv0).2 htv.le) le_rfl
  let K := fun p : ℝ × ℝ => (p.1,H p.2)
  let D := (Icc uIn t ×ˢ Icc V V0) ∩ K ⁻¹' d.domain
  have hChart := (bnc01_common_compact_charts hn hStar hV).1
  obtain ⟨hSol,hCone⟩ := strip2B_mixedExteriorChart d hu hV hSeam le_rfl hChart
  have hStart : H (b0VGamma n t) = t :=
    bnc01_common_centre hn hStar (htv.le.trans hv)
  have hFull : IsIncrDiffeoOn 4 H F (Icc (b0VGamma n t) V0)
      (Icc (H (b0VGamma n t)) X) :=
    (bnc01_common_compact_charts (A := b0VGamma n t) hn hStar
      ((b0Vchart_neg ht0).trans_le hV0)).1
  rw [hStart] at hFull
  have hTrace (w : ℝ) (hw : w ∈ Icc V V0) :
      d.radius (t,H w) = R w ∧ d.scalar (t,H w) = P w := by
    have hw' := hSub hw
    have hh := hFull.mapsTo hw'
    have hd : (t,H w) ∈ dataM uIn t X := Or.inr ⟨rfl,hh.1,hh.2⟩
    have hInv := hFull.leftInvOn hw'
    have hr := d.data.2.1 hd
    have hp := d.data.2.2 hd
    change d.radius (t,H w) = (mixedDatum t a XL (t,H w)).1 at hr
    change d.scalar (t,H w) = (mixedDatum t a XL (t,H w)).2.2 at hp
    simpa only [mixedDatum,ite_true,XL,hInv] using And.intro hr hp
  have hbCone (w : ℝ) (hw : w ∈ Icc (b0VGamma n t) V0) : (t,w) ∈ b0P n uIn V0 :=
    ⟨hu.le,ht0,hw.1,hw.2⟩
  have hSlope (w : ℝ) (hw : w ∈ Icc V V0) : 0 < partialV (b0P n uIn V0) rb (t,w) := by
    have hDer := trace_hasDerivWithinAt (fun x hx => hbCone x (hSub hx))
      (hBg.2.2.2.1.differentiableOn (by norm_num) _ (hbCone w (hSub hw)))
    rw [← hDer.derivWithin (uniqueDiffOn_Icc hV w hw)]
    exact hRv w hw
  let E : ExteriorSolutionFields t eps Λ V V0 := {
    domain := b0P n uIn V0
    domainEps := D
    OmegaSq := Ωb
    OmegaEpsSq := fun p => d.lapse (K p)*derivWithin H (Icc V V0) p.2
    radius := rb
    radiusEps := d.radius ∘ K
    phi := φb
    phiEps := d.scalar ∘ K
    hVCV0 := hV
    solution := hBg
    solutionEps := hSol
    cone := fun w hw => hbCone w (hSub hw)
    coneEps := hCone
    radius_data := fun w hw => (hTrace w hw).1.trans (hR w (hSub hw)).1
    scalar_data := fun w hw => (hTrace w hw).2.trans (hR w (hSub hw)).2
    dRadius_pos := hSlope }
  exact ⟨E,rfl,rfl,rfl,rfl,fun _ => ⟨rfl,rfl,rfl⟩⟩

end CriticalCollapse.RrChainC
