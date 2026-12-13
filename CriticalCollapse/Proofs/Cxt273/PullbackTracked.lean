module

public import CriticalCollapse.Proofs.Cxt273.GaugeTools
public import CriticalCollapse.Proofs.Cxt273.TrackedRestriction
public import CriticalCollapse.Proofs.Rs264.Gauge
public import CriticalCollapse.Proofs.GC3.C3xGC3
public import CriticalCollapse.Proofs.LocPos.Positivity

@[expose] public section
namespace CriticalCollapse.Cxt273
open Set CentreExt DoubleNull Loc4b ZClass Cext206 Rs264
open scoped ENNReal

/-- Graph node C3-UPG#restart, inherited gauge:
a C4 outgoing chart with finite fourth Holder jet pulls the local C3
solution and all its tracked quantities back to the exact closed restart
triangle. No third-order datum norm enters the domain size. -/
theorem pullback_tracked {Λ α u b c V : ℝ} {G Gi : ℝ → ℝ}
    {Ω r φ : ℝ × ℝ → ℝ}
    (hα : 1/2 < α ∧ α < 1) (hub : u < b) (hbc : b ≤ c)
    (hG : IsIncrDiffeoOn 4 G Gi (Icc u c) (G '' Icc u c))
    (hG0 : G u = 0) (hreach : G b ≤ V)
    (hG4 : holderSemi1 (α-1/2) (Icc u c) (iteratedDerivWithin 4 G (Icc u c)) < ⊤)
    (hs : IsDoubleNullSolution 3 Λ (centreTriangle 0 V) Ω r φ)
    (hc : HasRegularCentreOn Λ (centreTriangle 0 V) centerLine Ω r)
    (hφ3 : c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle 0 V)) (pullbackRhoT φ) < ⊤)
    (hr4 : c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle 0 V)) (pullbackRhoT r) < ⊤)
    (hω3 : c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle 0 V))
      (pullbackRhoT (fun p => Real.log (Ω p))) < ⊤) :
    let Ωn := fun p : ℝ × ℝ => Ω (G p.1,G p.2) *
      (derivWithin G (Icc u c) p.1*derivWithin G (Icc u c) p.2)
    let rn := fun p : ℝ × ℝ => r (G p.1,G p.2)
    let φn := fun p : ℝ × ℝ => φ (G p.1,G p.2)
    IsDoubleNullSolution 3 Λ (centreTriangle u b) Ωn rn φn ∧
    HasRegularCentreOn Λ (centreTriangle u b) centerLine Ωn rn ∧
    c3xWeightedDerivativeSize 3 α (rhoTDomain (centreTriangle u b)) (pullbackRhoT φn) < ⊤ ∧
    c3xHolderDerivativeSize 4 (α-1/2) (rhoTDomain (centreTriangle u b)) (pullbackRhoT rn) < ⊤ ∧
    c3xHolderDerivativeSize 3 (α-1/2) (rhoTDomain (centreTriangle u b))
      (pullbackRhoT (fun p => Real.log (Ωn p))) < ⊤ := by
  dsimp only
  let Q := centreTriangle u b
  let E := centreTriangle 0 (G b)
  let Ωn := fun p : ℝ × ℝ => Ω (G p.1,G p.2) *
    (derivWithin G (Icc u c) p.1*derivWithin G (Icc u c) p.2)
  let rn := fun p : ℝ × ℝ => r (G p.1,G p.2)
  let φn := fun p : ℝ × ℝ => φ (G p.1,G p.2)
  have hG3 : IsIncrDiffeoOn 3 G Gi (Icc u c) (G '' Icc u c) :=
    { hG with contDiffOn := hG.contDiffOn.of_le (by norm_num)
              contDiffOn_inv := hG.contDiffOn_inv.of_le (by norm_num) }
  have hGb : 0 < G b := by
    simpa only [hG0] using hG.strictMonoOn
      (show u ∈ Icc u c from ⟨le_rfl,hub.le.trans hbc⟩) ⟨hub.le,hbc⟩ hub
  have hbox : Q ⊆ Icc u c ×ˢ Icc u c :=
    fun p hp => ⟨⟨hp.1,(hp.2.1.trans hp.2.2).trans hbc⟩,⟨hp.1.trans hp.2.1,hp.2.2.trans hbc⟩⟩
  have himage : E = (fun p : ℝ × ℝ => (G p.1,G p.2)) '' Q :=
    (gtCtRs_chartTriangle hG3 hub hbc hG0).symm
  have hEV : E ⊆ centreTriangle 0 V := fun p hp => ⟨hp.1,hp.2.1,hp.2.2.trans hreach⟩
  have hUE := uniqueDiffOn_centreTriangle hGb
  have hUQ := uniqueDiffOn_centreTriangle hub
  have hUV := uniqueDiffOn_centreTriangle (hGb.trans_le hreach)
  have hsE := Model2.isDoubleNullSolution_mono hs hEV hUE
  have hs2 : IsDoubleNullSolution 2 Λ (centreTriangle 0 V) Ω r φ :=
    ⟨le_rfl,hs.2.1,hs.2.2.1.of_le (by norm_num),hs.2.2.2.1.of_le (by norm_num),
      hs.2.2.2.2.1.of_le (by norm_num),hs.2.2.2.2.2.1,hs.2.2.2.2.2.2⟩
  have hcE := C3Gauge.loc4Gauge_regularCentre_restrict hs2 hc hEV hUE
  have R : IsNullReparam 4 G Gi G Gi (Icc u c) (G '' Icc u c)
      (Icc u c) (G '' Icc u c) Q E := ⟨hG,hG,hbox,himage⟩
  have hΩlaw : ∀ p ∈ Q, Ω (G p.1,G p.2) =
      Ωn p / (derivWithin G (Icc u c) p.1*derivWithin G (Icc u c) p.2) := by
    intro p hp
    exact (mul_div_cancel_right₀ _ (mul_ne_zero
      (hG.derivWithin_pos (by norm_num) (hbox hp).1).ne'
      (hG.derivWithin_pos (by norm_num) (hbox hp).2).ne')).symm
  have hsol := (isDoubleNullSolution_reparam_iff R (fun _ _ => rfl) (fun _ _ => rfl) hΩlaw).mp hsE
  have hRC : HasRegularCentreOn Λ Q centerLine Ωn rn := by
    refine ⟨?_,?_,?_⟩
    · intro p hp
      exact hcE.1 _ ⟨(R.mem_image hp.1).1,congrArg G hp.2⟩
    · intro p hp
      exact hcE.2.1 _ ⟨(R.mem_image hp.1).1,fun he =>
        hp.2 (hG.strictMonoOn.injOn (hbox hp.1).1 (hbox hp.1).2 he)⟩
    · intro p hp
      have hm := (hawkingMass_sign_reparam R (fun _ _ => rfl) (fun _ _ => rfl) hΩlaw hsol hp.1).1
      exact hm.symm.trans (hcE.2.2 _ ⟨(R.mem_image hp.1).1,congrArg G hp.2⟩)
  have hsub : rhoTDomain E ⊆ rhoTDomain (centreTriangle 0 V) := fun _ hp => hEV hp
  have hE' := uniqueDiffOn_rhoTDomain hUE
  have hV' := uniqueDiffOn_rhoTDomain hUV
  have hpE := (weightedSize_mono_congr hsub hE' hV' (contDiffOn_pullbackRhoT hs.2.2.2.2.1)
    (fun _ _ => rfl)).trans_lt hφ3
  have hrE := (holderSize_mono_congr hsub hE' hV' (contDiffOn_pullbackRhoT hs.2.2.2.1)
    (fun _ _ => rfl)).trans_lt hr4
  have hwE := (holderSize_mono_congr hsub hE' hV' (contDiffOn_pullbackRhoT
    (hs.2.2.1.log (fun p hp => (hs.2.2.2.2.2.1 p hp).ne'))) (fun _ _ => rfl)).trans_lt hω3
  obtain ⟨s,_,hslopes⟩ := Gauge3.ctxGc_compact_slopes hG3
  have hinterval : 0 < c-u := by linarith
  have hbox' : Q ⊆ Icc u (u+(c-u)) ×ˢ Icc u (u+(c-u)) := by simpa only [add_sub_cancel] using hbox
  have himage' : E = (fun p : ℝ × ℝ => (G p.1,G p.2)) '' Q := himage
  have hscalar := GC3.c3xGC_clauseII_of_convex hα.1.le hα.2.le
    (by simpa only [add_sub_cancel] using hG)
    (by simpa only [add_sub_cancel] using hslopes)
    (convex_centreTriangle u b) (LocPos.isCompact_centreTriangle u b) hUQ (fun _ hp => hp.2.1) hUE
    hbox' himage' (fun _ _ => rfl)
    (by simpa only [add_sub_cancel] using third_lipschitz_on_interval (by linarith : u < c) hG.contDiffOn)
    hsE.2.2.2.2.1 hpE
  have hgeometry := GC3.c3xGC_clauseIII_of_convex (by linarith only [hα.1] : 0 ≤ α-1/2)
    (by linarith only [hα.2] : α-1/2 ≤ 1)
    (by simpa only [add_sub_cancel] using hG)
    (by simpa only [add_sub_cancel] using hslopes)
    (convex_centreTriangle u b) (LocPos.isCompact_centreTriangle u b) hUQ (fun _ hp => hp.2.1) hUE
    hbox' himage' (fun _ _ => rfl) (by simpa only [add_sub_cancel] using hΩlaw)
    (by simpa only [add_sub_cancel] using hG4) hsE.2.2.2.1 hsE.2.2.1 hsE.2.2.2.2.2.1 hrE hwE
  exact ⟨hsol,hRC,hscalar,hgeometry⟩

end CriticalCollapse.Cxt273
