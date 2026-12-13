module

public import CriticalCollapse.Proofs.RrChainC.StripOriginalMixedSolution
public import CriticalCollapse.Proofs.BnChainA.CommonConeVertex
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Section2.HasCenterData

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set B0 BnChainA GammaCe Gcc258 Geom LocRi191

/-- STRIP2-B (Definition 6.1, STRIP2-CLOSE §§2.1–2.2 and §2.10).
The prescribed mixed development supplies the original-coordinate
interior cone carrier, with its centre lapse normalization and the
same fields through the end of the first strip. -/
theorem strip2B_interiorFields {n : ℕ} (hn : 4 ≤ n)
    {Λ eps uIn t v vStar V0 : ℝ} (hu : uIn < t) (htv : t < v)
    (hv : v < vStar) (hStar : vStar < 0) (hV0 : 0 ≤ V0)
    {Ωb rb φb : ℝ × ℝ → ℝ} {aBg : ℝ → ℝ}
    (hBg : IsDoubleNullSolution 3 Λ (b0D uIn) Ωb rb φb)
    (hCenter : HasCenterData (b0D uIn) aBg Ωb rb φb)
    (hRv : ∀ w ∈ Ico t 0, 0 < partialV (b0D uIn) rb (t,w))
    (a O G R P : ℝ → ℝ) (hO : O t = 1)
    (hG : ∀ w ∈ Ico (b0VGamma n t) 0,
      G w = 2*(n : ℝ)*|w|^((2*n-1 : ℕ) : ℝ)*O (inverseOutgoingChart n w))
    (hRP : ∀ w ∈ Ico t 0, R (b0Vchart n w) = rb (t,w) ∧
      P (b0Vchart n w) = (1-eps)*φb (t,w)) :
    let H := bnc01CommonCoordinate n vStar
    let F := Function.invFunOn H (Icc (b0VGamma n t) V0)
    let X := H V0
    let XL := fun x => (R (F x), Real.log (derivWithin F (Icc t X) x * G (F x)), P (F x))
    ∀ (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
      (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2)),
    ∃ I : NonCollapsingInteriorData t eps Λ,
      I.domain = b0D uIn ∧ I.OmegaSq = Ωb ∧ I.radius = rb ∧ I.phi = φb ∧
      (∀ p ∈ d.domain, p.2 ≤ v → p ∈ I.domainEps ∧
        I.OmegaEpsSq p = d.lapse p ∧ I.radiusEps p = d.radius p ∧ I.phiEps p = d.scalar p) ∧
      ∀ w ∈ Icc t v, Real.log (I.OmegaEpsSq (t,w)) = Real.log (O w) := by
  intro H F X XL d
  have hn1 : 1 ≤ n := by omega
  have htStar := htv.trans hv
  have ht0 := htStar.trans hStar
  have hFull := (bnc01_common_compact_charts (A := b0VGamma n t) hn1 hStar
    ((b0Vchart_neg ht0).trans_le hV0)).1
  change DoubleNull.IsIncrDiffeoOn 4 H F (Icc (b0VGamma n t) V0)
    (Icc (H (b0VGamma n t)) X) at hFull
  have hHt : H (b0VGamma n t) = t := bnc01_common_centre hn1 hStar htStar.le
  rw [hHt] at hFull
  obtain ⟨hSol,hCone,hAgree⟩ := strip2B_originalMixedSolution hn1 hu htv hv hStar hV0 d
  let K := H ∘ b0Vchart n
  let L := fun p : ℝ × ℝ => (p.1,K p.2)
  let S := {p : ℝ × ℝ | p.2 ∈ Ico uIn 0 ∧ L p ∈ d.domain}
  let Ω := fun p => d.lapse (L p)*derivWithin K (Ico uIn 0) p.2
  let r := d.radius ∘ L
  let φ := d.scalar ∘ L
  have hConeBg (w : ℝ) (hw : w ∈ Ico t 0) : (t,w) ∈ b0D uIn :=
    ⟨hu.le,hw.1,hw.2⟩
  have hDataRP (w : ℝ) (hw : w ∈ Ico t 0) :
      r (t,w) = rb (t,w) ∧ φ (t,w) = (1-eps)*φb (t,w) := by
    have hwP : b0Vchart n w ∈ Icc (b0VGamma n t) V0 :=
      ⟨(b0Vchart_le_iff hn1 ht0 hw.2).2 hw.1,(b0Vchart_neg hw.2).le.trans hV0⟩
    have hImg := hFull.mapsTo hwP
    have hm : (t,K w) ∈ dataM uIn t X := Or.inr ⟨rfl,hImg.1,hImg.2⟩
    have hF : F (K w) = b0Vchart n w := hFull.leftInvOn hwP
    have hr := d.data.2.1 hm
    have hp := d.data.2.2 hm
    change d.radius (t,K w) = (mixedDatum t a XL (t,K w)).1 at hr
    change d.scalar (t,K w) = (mixedDatum t a XL (t,K w)).2.2 at hp
    simp only [mixedDatum,ite_true,XL,hF] at hr hp
    exact ⟨hr.trans (hRP w hw).1,hp.trans (hRP w hw).2⟩
  have hReadG : ∀ w ∈ Icc t vStar,
      R (b0Vchart n w) = rb (t,w) ∧
      G (b0Vchart n w) = (2*(n:ℝ)*|b0Vchart n w|^(2*(n:ℝ)-1))*O w ∧
      P (b0Vchart n w) = (1-eps)*φb (t,w) := by
    intro w hw
    have hw0 := hw.2.trans_lt hStar
    have hrp := hRP w ⟨hw.1,hw0⟩
    have hg := hG (b0Vchart n w)
      ⟨(b0Vchart_le_iff hn1 ht0 hw0).2 hw.1,b0Vchart_neg hw0⟩
    rw [bnc01_power_inverse hn1 hw0,
      Nat.cast_sub (by omega : 1 ≤ 2*n),Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at hg
    exact ⟨hrp.1,hg,hrp.2⟩
  have hRead := bndO1_common_cone_negative_trace hn htStar hStar hV0 hReadG
  have hLapse (w : ℝ) (hw : w ∈ Icc t v) :
      Ω (t,w) = Real.exp (Real.log (O w)) := by
    have hTop : v ≤ X := by
      rw [← bnc01_common_centre (n := n) hn1 hStar hv.le]
      exact (bnc01_common_smooth hn1 hStar).2.1.monotone
        ((b0Vchart_neg (hv.trans hStar)).le.trans hV0)
    have hm : (t,w) ∈ dataM uIn t X := Or.inr ⟨rfl,hw.1,hw.2.trans hTop⟩
    have hL := d.data.1 hm
    change d.lapse (t,w) = Real.exp ((mixedDatum t a XL (t,w)).2.1) at hL
    simp only [mixedDatum,ite_true,XL] at hL
    have h := (hRead w ⟨hw.1,hw.2.trans hv.le⟩).2.1
    change Real.log (derivWithin F (Icc t X) w * G (F w)) = Real.log (O w) at h
    exact (hAgree (t,w) (d.contains hm) hw.2).2.1.trans (hL.trans (congrArg Real.exp h))
  have hNorm := hCenter.2 (t,t) (hConeBg t ⟨le_rfl,ht0⟩) rfl
  let I : NonCollapsingInteriorData t eps Λ := {
    domain := b0D uIn
    domainEps := S
    OmegaSq := Ωb
    OmegaEpsSq := Ω
    radius := rb
    radiusEps := r
    phi := φb
    phiEps := φ
    ha := ht0
    solution := hBg
    solutionEps := hSol
    cone := hConeBg
    coneEps := hCone
    radius_data := fun w hw => (hDataRP w hw).1
    scalar_data := fun w hw => (hDataRP w hw).2
    dRadius_pos := hRv
    Omega_vertex := hNorm.2.2.2.2.1
    OmegaEps_vertex := by rw [hLapse t ⟨le_rfl,htv.le⟩,hO,Real.log_one,Real.exp_zero]
    dRadius_vertex := hNorm.1 }
  exact ⟨I,rfl,rfl,rfl,rfl,hAgree,fun w hw => by rw [show I.OmegaEpsSq (t,w) = Ω (t,w) from rfl,
    hLapse w hw,Real.log_exp]⟩

end CriticalCollapse.RrChainC
