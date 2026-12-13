module

public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import Mathlib.Analysis.Calculus.FDeriv.Const

@[expose] public section

namespace CriticalCollapse.Cond

open Set NCData Elem Rrx294 RrChainC

set_option autoImplicit false

private theorem closedFirstStrip (c Λ uIn eps : ℝ) :
    IsClosed (firstStrip c Λ uIn eps) := by
  have hCurve : Continuous (vCurveEps c Λ eps) := by
    unfold vCurveEps
    exact continuous_const.mul (continuous_abs.rpow_const fun _ => Or.inr (by
      unfold alphaEps
      positivity))
  exact (((isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le (hCurve.comp continuous_fst) continuous_snd).inter
        (isClosed_le continuous_snd continuous_const)))).inter
          (isClosed_le continuous_snd continuous_const))

/-- The right-hand closed physical side is the closure of its strict side. -/
theorem rr64b_rightClosure {c Λ uIn eps : ℝ} (hΛ : Λ < 0) (he : 0 < eps)
    (hd : cEps c eps ≠ 0) (htop : uEps eps < epsilonSeam c Λ eps) :
    let S := firstStrip c Λ uIn eps
    closure (S ∩ Prod.snd ⁻¹' Ioi (uEps eps)) = S ∩ Prod.snd ⁻¹' Ici (uEps eps) := by
  intro S
  have hneg := vCurveEps_neg c Λ eps (uEps eps) hΛ hd (uEps_neg he)
  apply Subset.antisymm
  · exact closure_minimal (fun _ hp => ⟨hp.1, hp.2.le⟩)
      ((closedFirstStrip c Λ uIn eps).inter (isClosed_Ici.preimage continuous_snd))
  · intro p hp
    rcases lt_or_eq_of_le hp.2 with hpgt | hpeq
    · exact subset_closure ⟨hp.1, hpgt⟩
    · let line := fun v : ℝ => (p.1, v)
      have hl : p.2 ∈ closure (Ioo (uEps eps) (epsilonSeam c Λ eps)) := by
        rw [closure_Ioo htop.ne, ← hpeq]
        exact ⟨le_rfl, htop.le⟩
      have hmap : line '' Ioo (uEps eps) (epsilonSeam c Λ eps) ⊆
          S ∩ Prod.snd ⁻¹' Ioi (uEps eps) := by
        rintro _ ⟨v, hv, rfl⟩
        have hv' : p.2 < v := hpeq ▸ hv.1
        exact ⟨⟨⟨hp.1.1.1, hp.1.1.2.1, hp.1.1.2.2.1.trans hv'.le,
          hv.2.le.trans hneg.le⟩, hv.2.le⟩, hv.1⟩
      exact closure_mono hmap (mem_closure_image
        (continuous_const.prodMk continuous_id).continuousAt hl)

/-- The left-hand closed side is the closure of its strict side whenever
the incoming edge is away from the matching-curve crossing. -/
theorem rr64b_leftClosure {c Λ uIn eps : ℝ} (hΛ : Λ < 0) (he : 0 < eps)
    (hd : cEps c eps ≠ 0) (hne : vCurveEps c Λ eps uIn ≠ uEps eps) :
    let S := firstStrip c Λ uIn eps
    closure (S ∩ Prod.snd ⁻¹' Iio (uEps eps)) = S ∩ Prod.snd ⁻¹' Iic (uEps eps) := by
  intro S
  let t := uEps eps
  let C := vCurveEps c Λ eps
  let A := S ∩ Prod.snd ⁻¹' Iio t
  have ht := uEps_neg he
  have hmono := rr64bW_curveStrictMono hΛ hd
  have vertical (p : ℝ × ℝ) (hp : p ∈ S) (hpt : p.2 = t) (hlo : C p.1 < t) :
      p ∈ closure A := by
    let line := fun v : ℝ => (p.1,v)
    have hl : p.2 ∈ closure (Ioo (C p.1) t) := by
      rw [closure_Ioo hlo.ne,hpt]
      exact ⟨hlo.le,le_rfl⟩
    have hmap : line '' Ioo (C p.1) t ⊆ A := by
      rintro _ ⟨v,hv,rfl⟩
      have hv' : v ≤ p.2 := hpt ▸ hv.2.le
      exact ⟨⟨⟨hp.1.1,hp.1.2.1,hv.1.le,hv'.trans hp.1.2.2.2⟩,hv'.trans hp.2⟩,hv.2⟩
    exact closure_mono hmap (mem_closure_image
      (continuous_const.prodMk continuous_id).continuousAt hl)
  apply Subset.antisymm
  · exact closure_minimal (fun _ hp => ⟨hp.1,hp.2.le⟩)
      ((closedFirstStrip c Λ uIn eps).inter (isClosed_Iic.preimage continuous_snd))
  · intro p hp
    rcases lt_or_eq_of_le hp.2 with hlt | heq
    · exact subset_closure ⟨hp.1,hlt⟩
    · have hC : C p.1 ≤ t := hp.1.1.2.2.1.trans_eq heq
      rcases lt_or_eq_of_le hC with hCp | hCp
      · exact vertical p hp.1 heq hCp
      · have hpu : uIn < p.1 := lt_of_le_of_ne hp.1.1.1 (fun h => hne (h ▸ hCp))
        let line := fun u : ℝ => (u,p.2)
        have hl : p.1 ∈ closure (Ioo uIn p.1) := by
          rw [closure_Ioo hpu.ne]
          exact ⟨hpu.le,le_rfl⟩
        have hmap : line '' Ioo uIn p.1 ⊆ closure A := by
          rintro _ ⟨u,hu,rfl⟩
          have hut : u ≤ t := hu.2.le.trans hp.1.1.2.1
          have huC : C u < t :=
            (hmono (hut.trans ht.le) (hp.1.1.2.1.trans ht.le) hu.2).trans_eq hCp
          exact vertical _ ⟨⟨hu.1.le,hut,huC.le.trans_eq heq.symm,hp.1.1.2.2.2⟩,hp.1.2⟩ heq huC
        exact closure_minimal hmap isClosed_closure (mem_closure_image
          (continuous_id.prodMk continuous_const).continuousAt hl)

/-- At the incoming crossing the strict left side is empty, while the
closed left side is a singleton. -/
theorem rr64b_leftAtIncomingCrossing {c Λ uIn eps : ℝ} (hΛ : Λ < 0) (he : 0 < eps)
    (hd : cEps c eps ≠ 0) (hIn : uIn ≤ uEps eps)
    (htop : uEps eps ≤ epsilonSeam c Λ eps) (hcross : vCurveEps c Λ eps uIn = uEps eps) :
    let S := firstStrip c Λ uIn eps
    S ∩ Prod.snd ⁻¹' Iio (uEps eps) = ∅ ∧
      S ∩ Prod.snd ⁻¹' Iic (uEps eps) = {(uIn,uEps eps)} := by
  intro S
  have ht := uEps_neg he
  have hmono := rr64bW_curveStrictMono hΛ hd
  have hmin : ∀ p ∈ S, uEps eps ≤ vCurveEps c Λ eps p.1 := fun p hp =>
    hcross.ge.trans (hmono.monotoneOn (hIn.trans ht.le) (hp.1.2.1.trans ht.le) hp.1.1)
  constructor
  · exact eq_empty_iff_forall_notMem.mpr
      (fun p hp => hp.2.not_ge ((hmin p hp.1).trans hp.1.1.2.2.1))
  · ext p
    constructor
    · intro hp
      have hv : p.2 = uEps eps := le_antisymm hp.2 ((hmin p hp.1).trans hp.1.1.2.2.1)
      have hc : vCurveEps c Λ eps p.1 = uEps eps :=
        le_antisymm (hp.1.1.2.2.1.trans hp.2) (hmin p hp.1)
      have hu := hmono.injOn (hp.1.1.2.1.trans ht.le) (hIn.trans ht.le) (hc.trans hcross.symm)
      exact mem_singleton_iff.mpr (Prod.ext hu hv)
    · rintro rfl
      exact ⟨⟨⟨le_rfl,hIn,hcross.le,ht.le⟩,htop⟩,le_rfl⟩

/-- The audited seam jump on closure readings can give the literal
second-lapse jump at a singleton left side only when the left limit
given by the seam contract vanishes. -/
theorem rr64b_lapseJumpAtSingleton_iff
    {right : Set (ℝ × ℝ)} {p : ℝ × ℝ} {logHat : ℝ × ℝ → ℝ}
    {leftLimit rightLimit jump : ℝ}
    (hRight : partialV right (partialV right logHat) p = rightLimit)
    (hJump : rightLimit - leftLimit = jump) :
    partialV right (partialV right logHat) p -
      partialV {p} (partialV {p} logHat) p = jump ↔ leftLimit = 0 := by
  have hZero : ∀ f : ℝ × ℝ → ℝ, partialV {p} f p = 0 := by
    intro f
    unfold partialV
    rw [fderivWithin, ite_eq_left (hasFDerivWithinAt_singleton f p)]
    rfl
  rw [hRight, hZero, sub_zero, ← hJump]
  constructor <;> intro h <;> linarith

end CriticalCollapse.Cond
