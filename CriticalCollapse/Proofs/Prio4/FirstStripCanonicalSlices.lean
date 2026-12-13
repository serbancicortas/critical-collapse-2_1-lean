module

public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.RiiEps.RadialOperatorJets
public import CriticalCollapse.Proofs.RrChainC.WeightGeometry
public import CriticalCollapse.Proofs.Rrx294.BondiJets
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer

@[expose] public section
namespace CriticalCollapse.Prio4
open Set Elem NCData RrChainC Rrx294 RiiEps BondiConv2 Gt36 BdBondi EpsChainB

/-- RIIE1-BD (source L.2561), exact fixed-u sections of the physical
first strip. The terminal section consists of the separating-curve point.
On each earlier section both literal characteristic endpoints are retained. -/
theorem firstStrip_fixedUSlice {c Λ uIn eps u : ℝ} (hΛ : Λ < 0)
    (he : 0 < eps) (hc : cEps c eps ≠ 0) :
    fixedUSlice (firstStrip c Λ uIn eps) u =
      if u ∈ Icc uIn (uEps eps) then
        Icc (vCurveEps c Λ eps u) (epsilonSeam c Λ eps) else ∅ := by
  have hSeam : epsilonSeam c Λ eps < 0 :=
    vCurveEps_neg c Λ eps (uEps eps) hΛ hc (uEps_neg he)
  ext v
  change (uIn ≤ u ∧ u ≤ uEps eps ∧ vCurveEps c Λ eps u ≤ v ∧ v ≤ 0) ∧
    v ≤ epsilonSeam c Λ eps ↔ _
  by_cases hu : u ∈ Icc uIn (uEps eps)
  · rw [ite_eq_left hu,mem_Icc]
    exact ⟨fun h => ⟨h.1.2.2.1,h.2⟩,
      fun h => ⟨⟨hu.1,hu.2,h.1,h.2.trans hSeam.le⟩,h.2⟩⟩
  · rw [ite_eq_right hu,mem_empty_iff_false]
    exact ⟨fun h => hu ⟨h.1.1,h.1.2.1⟩,False.elim⟩

/-- RIIE1-BD (source L.896–898 and L.2616–2621), canonical radial
jets on each nondegenerate fixed-u section of the actual first strip.
The inverse is the restriction of the physical Bondi map of the full
first strip. The proof uses the source within-domain operators on
both characteristic boundaries. -/
theorem firstStrip_sourceRadialJet {c Λ uIn eps : ℝ} {O r phi f : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hc : cEps c eps ≠ 0) :
    let S := firstStrip c Λ uIn eps
    IsDoubleNullSolution 3 Λ S O r phi →
    (∀ p ∈ S, 0 < partialV S r p) →
    ContDiffOn ℝ 3 f S →
    ∀ p ∈ S, p.1 < uEps eps → ∀ j : ℕ, j ≤ 3 →
      sourceRadialJet S r f j p = ((radial S r)^[j] f) p := by
  intro S hs hr hf p hp hbefore j hj
  let a := vCurveEps c Λ eps p.1
  let b := epsilonSeam c Λ eps
  have hab : a < b := rr64bW_curveStrictMono hΛ hc
    (hbefore.trans (uEps_neg he)).le (uEps_neg he).le hbefore
  have hslice : fixedUSlice S p.1 = Icc a b := by
    rw [show S = firstStrip c Λ uIn eps from rfl,firstStrip_fixedUSlice hΛ he hc,
      ite_eq_left (show p.1 ∈ Icc uIn (uEps eps) from ⟨hp.1.1,hp.1.2.1⟩)]
  have hsections (u : ℝ) : (fixedUSlice S u).OrdConnected := by
    rw [show S = firstStrip c Λ uIn eps from rfl,firstStrip_fixedUSlice hΛ he hc]
    split
    · exact ordConnected_Icc
    · exact ordConnected_empty
  have hinj := gt36_injOn hsections (hs.2.2.2.1.differentiableOn (by norm_num)) hr
  have hvI : p.2 ∈ Icc a b := ⟨hp.1.2.2.1,hp.2⟩
  have hEq := bondi_scalar_slice_radial_jets (phi := f) hslice hinj j
    (r p) (show r p ∈ (fun v => r (p.1,v)) '' Icc a b from ⟨p.2,hvI,by cases p; rfl⟩)
  exact hEq.trans
    (radialSliceData_iterated_radial hab hslice hs.2.1 hs.2.2.2.1 hf hr j hj p.2 hvI)

/-- RIIE1-BD (source L.2561), the actual Bondi radial image at the tip
of the first strip is a singleton. The exact domain applies to every
radius field and follows before any derivative estimates are supplied. -/
theorem firstStrip_terminalBondiSlice {c Λ uIn eps : ℝ} (r : ℝ × ℝ → ℝ)
    (hΛ : Λ < 0) (he : 0 < eps) (hc : cEps c eps ≠ 0)
    (hIn : uIn ≤ uEps eps) :
    fixedUSlice (bondiMap r '' firstStrip c Λ uIn eps) (uEps eps) =
      {r (uEps eps,epsilonSeam c Λ eps)} := by
  rw [fixed_u_bondi_image,firstStrip_fixedUSlice hΛ he hc,
    ite_eq_left (show uEps eps ∈ Icc uIn (uEps eps) from ⟨hIn,le_rfl⟩)]
  change (fun v => r (uEps eps,v)) '' Icc (epsilonSeam c Λ eps) (epsilonSeam c Λ eps) = _
  rw [Icc_self,image_singleton]

/-- RIIE1-BD (source L.2561 and L.2616–2621), terminal seam closure.
The tip is approached on the common seam by points with nondegenerate
sections. This supplies the geometric limit for inequalities expressed
using continuous ambient Bondi jets. -/
theorem firstStrip_terminal_mem_closure {c Λ uIn eps : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hc : cEps c eps ≠ 0)
    (hIn : uIn < uEps eps) :
    (uEps eps,epsilonSeam c Λ eps) ∈
      closure {p ∈ firstStrip c Λ uIn eps | p.1 < uEps eps} := by
  let ray := fun u : ℝ => (u,epsilonSeam c Λ eps)
  have hmap : MapsTo ray (Ioo uIn (uEps eps))
      {p ∈ firstStrip c Λ uIn eps | p.1 < uEps eps} := by
    intro u hu
    have ht := uEps_neg he
    have hcurve := rr64bW_curveStrictMono hΛ hc (hu.2.trans ht).le ht.le hu.2
    have hseam := vCurveEps_neg c Λ eps (uEps eps) hΛ hc ht
    exact ⟨⟨⟨hu.1.le,hu.2.le,hcurve.le,hseam.le⟩,le_rfl⟩,hu.2⟩
  have ht : uEps eps ∈ closure (Ioo uIn (uEps eps)) := by
    rw [closure_Ioo hIn.ne]
    exact ⟨hIn.le,le_rfl⟩
  exact map_mem_closure (f := ray) (continuous_id.prodMk continuous_const) ht hmap

/-- RIIE1-BD (source L.2585 and L.2616–2621), the physical
epsilon power chart gives the same Bondi image and the same radial jets
as the original null chart. The inverse fields agree on the full physical
Bondi image, so the within-domain derivative remains one on that image. -/
theorem firstStrip_sourceRadialJet_powerChart {c Λ uIn eps : ℝ}
    {O r phi f : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (he : 0 < eps)
    (hc : cEps c eps ≠ 0) (ha : (cEps c eps)^2 < 1) :
    let S := firstStrip c Λ uIn eps
    let a := 1-(cEps c eps)^2
    let toPower := fun p : ℝ × ℝ => (p.1,negativePowerChart a p.2)
    let fromPower := fun p : ℝ × ℝ => (p.1,negativePowerChart a⁻¹ p.2)
    let E := toPower '' S
    IsDoubleNullSolution 3 Λ S O r phi →
    (∀ p ∈ S, 0 < partialV S r p) →
    bondiMap (r ∘ fromPower) '' E = bondiMap r '' S ∧
    ∀ p ∈ S, ∀ k : ℕ,
      sourceRadialJet E (r ∘ fromPower) (f ∘ fromPower) k (toPower p) =
        sourceRadialJet S r f k p := by
  intro S a toPower fromPower E hs hr
  have hrep := firstStripPower_nullReparam hΛ he hc ha 4 (uIn := uIn)
  have hBack : LeftInvOn fromPower toPower S := by
    intro p hp
    exact Prod.ext rfl (hrep.hg.leftInvOn (hrep.sub hp).2)
  have hPair (p : ℝ × ℝ) (hp : p ∈ S) :
      bondiMap (r ∘ fromPower) (toPower p) = bondiMap r p :=
    Prod.ext rfl (congrArg r (hBack hp))
  have hImage : bondiMap (r ∘ fromPower) '' E = bondiMap r '' S := by
    ext q
    constructor
    · rintro ⟨_,⟨p,hp,rfl⟩,hq⟩
      exact ⟨p,hp,(hPair p hp).symm.trans hq⟩
    · rintro ⟨p,hp,hq⟩
      exact ⟨toPower p,mem_image_of_mem _ hp,(hPair p hp).trans hq⟩
  have hSections (u : ℝ) : (fixedUSlice S u).OrdConnected := by
    rw [show S = firstStrip c Λ uIn eps from rfl,firstStrip_fixedUSlice hΛ he hc]
    split
    · exact ordConnected_Icc
    · exact ordConnected_empty
  have hInj := gt36_injOn hSections (hs.2.2.2.1.differentiableOn (by norm_num)) hr
  have hInjPower : InjOn (bondiMap (r ∘ fromPower)) E := by
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩ hEq
    rw [hPair p hp,hPair q hq] at hEq
    exact congrArg toPower (hInj hp hq hEq)
  have hFields : EqOn (sourceBondiField E (r ∘ fromPower) (f ∘ fromPower))
      (sourceBondiField S r f) (bondiMap r '' S) := by
    rintro _ ⟨p,hp,rfl⟩
    unfold sourceBondiField
    conv_lhs => rw [← hPair p hp]
    rw [hInjPower.leftInvOn_invFunOn (mem_image_of_mem _ hp), hInj.leftInvOn_invFunOn hp]
    exact congrArg f (hBack hp)
  refine ⟨hImage,?_⟩
  intro p hp k
  change iteratedDerivWithin k
      (fun ρ => sourceBondiField E (r ∘ fromPower) (f ∘ fromPower) (p.1,ρ))
      (fixedUSlice (bondiMap (r ∘ fromPower) '' E) p.1) (r (fromPower (toPower p))) = _
  rw [hBack hp,hImage]
  have hMem : r p ∈ fixedUSlice (bondiMap r '' S) p.1 := mem_image_of_mem _ hp
  have hSlice : EqOn
      (fun ρ : ℝ => sourceBondiField E (r ∘ fromPower) (f ∘ fromPower) (p.1,ρ))
      (fun ρ : ℝ => sourceBondiField S r f (p.1,ρ))
      (fixedUSlice (bondiMap r '' S) p.1) :=
    fun ρ hρ => hFields (show (p.1,ρ) ∈ bondiMap r '' S from hρ)
  exact iteratedDerivWithin_congr (n := k) hSlice hMem

end CriticalCollapse.Prio4
