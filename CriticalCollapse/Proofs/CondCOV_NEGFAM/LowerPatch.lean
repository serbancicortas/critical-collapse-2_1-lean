module

public import CriticalCollapse.Proofs.CondCOV_NEGFAM.CutGeometry
public import CriticalCollapse.Proofs.NonColl.CentreNormalization
public import CriticalCollapse.Proofs.RrChainD.SourceSeamInWholeCone

@[expose] public section
namespace CriticalCollapse.Cond

open Set Function B0 B0x287 BnChainA DoubleNull Elem FrontierBP Geom LocRi191 NCData Rrx294

/-- Before the epsilon seam the chosen mixed chart is the paper v-chart.
The same fields restrict to the lower polygon with the normalized centre,
prescribed terminal cone, and positive slope on its entire closed domain. -/
theorem COV_NEGFAM_lower_patch {n : ℕ} (hn : 4 ≤ n) {Λ κ CE CI a u V₀ ε W : ℝ}
    (hΛ : Λ < 0) (hau : a ≤ u) (hut : u < uEps ε) (hW : W ∈ Ioo 0 V₀)
    {Ωb rb φb : ℝ × ℝ → ℝ} (hBg : IsB0Background n Λ κ CE CI a V₀ Ωb rb φb) :
    let c := b0c n
    let t := uEps ε
    let s := epsilonSeam c Λ ε
    let b := b0vC n Λ t
    let z := vCurveEps c Λ ε u
    let L := Icc (b0VGamma n t) V₀
    t < s → s < b → b < 0 → z ≤ s →
    ∀ {K J : ℝ → ℝ}, IsIncrDiffeoOn 4 K (invFunOn K L) L (Icc t (K V₀)) →
    EqOn K (GammaCe.inverseOutgoingChart n) (Icc (b0VGamma n t) (b0VC n Λ t)) →
    (∀ V, HasDerivAt K (J V) V ∧ 0 < J V) →
    ∀ {Ωd rd φd : ℝ × ℝ → ℝ} (dev : BackwardDevelopment 3 Λ (kM u t (K V₀))
      (dataM u t (K V₀)) centerLine (phiCenterLog (cEps c ε)) Ωd rd φd),
    dev.domain = kM u t (K V₀) →
    (∀ V ∈ L, dev.radius (t,K V) = rb (t,V) ∧ dev.scalar (t,K V) = (1-ε)*φb (t,V)) →
    let P := kM u t s
    (if z ≤ t then z else K (b0Vchart n z)) = z ∧ K (epsilonVSeam n c Λ ε) = s ∧
    s ≤ K W ∧ IsDoubleNullSolution 3 Λ P dev.lapse dev.radius dev.scalar ∧
    HasCenterData P (phiCenterLog (cEps c ε)) dev.lapse dev.radius dev.scalar ∧
    (∀ p ∈ P, 0 < partialV P dev.radius p) ∧
    (∀ v ∈ Icc t s, dev.radius (t,v) = rb (t,b0Vchart n v) ∧
      dev.scalar (t,v) = (1-ε)*φb (t,b0Vchart n v)) := by
  intro c t s b z L hts hsb hb hzs K J hK hInner hJ Ωd rd φd dev hFull hTop P
  have hn₁ : 1 ≤ n := by omega
  have ht := hts.trans (hsb.trans hb)
  have hV := hW.1.trans hW.2
  have hId (v : ℝ) (hv : v ∈ Icc t s) : K (b0Vchart n v) = v :=
    (RrChainD.strip2G_wholeCone_seamChart hn₁ (hts.trans hsb) hv.1
      (hv.2.trans hsb.le) hb hInner (fun V => (hJ V).1)).1
  have hs := hId s ⟨hts.le,le_rfl⟩
  have mem (v : ℝ) (hv : v ∈ Icc t s) : b0Vchart n v ∈ L :=
    ⟨(b0Vchart_le_iff hn₁ ht (hv.2.trans_lt (hsb.trans hb))).2 hv.1,
      (b0Vchart_neg (hv.2.trans_lt (hsb.trans hb))).le.trans hV.le⟩
  have hX : s ≤ K W := hs ▸ hK.strictMonoOn.monotoneOn (mem s ⟨hts.le,le_rfl⟩)
    ⟨(b0Vchart_neg ht).le.trans hW.1.le,hW.2.le⟩ ((b0Vchart_neg (hsb.trans hb)).le.trans hW.1.le)
  let D := kM u t (K W)
  have hSub : P ⊆ D := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hX⟩
  have hUD := gtContU_uniqueDiff_kM hut hts
  obtain ⟨_,_,hSol,_,hSlope⟩ := NegativeCut.retained_cut_on_domain hn hΛ hau hut ht hW
    hBg hK hJ dev hFull (fun V hv => (hTop V hv).1)
  have hMaxSub : P ⊆ dev.domain := by
    rw [hFull]
    have hEnd := (hK.mapsTo (show W ∈ L from ⟨(b0Vchart_neg ht).le.trans hW.1.le,hW.2.le⟩)).2
    exact fun p hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans (hX.trans hEnd)⟩
  have hCentre := NonColl.nonCollapsingDataDefinition_centerNormalization hut
    (fun y hy => by
      unfold phiCenterLog
      fun_prop (disch := linarith only [hy.2,ht])) dev
  refine ⟨?_,hs,hX,Model2.isDoubleNullSolution_mono hSol hSub hUD,
    hasCenterData_restrict (gtContU_solution_two dev.solution) hCentre hMaxSub hUD,?_,?_⟩
  · split_ifs with hz
    · rfl
    · exact hId z ⟨(lt_of_not_ge hz).le,hzs⟩
  · intro p hp
    rw [Model2.partialV_subset hSub hUD hp (hSol.2.2.2.1.differentiableOn (by norm_num) p (hSub hp))]
    exact hSlope _ (hSub hp)
  · intro v hv
    simpa only [hId v hv] using hTop _ (mem v hv)

end CriticalCollapse.Cond
