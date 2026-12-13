module

public import CriticalCollapse.Proofs.B0ChainA.GluePartial

@[expose] public section

namespace CriticalCollapse.B0ChainA

open Set B0 B0x287

/-- Graph node B0-SOL#glue-across-C:
matching physical jets through m+1 makes the jets of all three nonlinear wave
sources match through m. The sources use only r, log lapse, and first derivatives
of r and phi. This proves the nonlinear induction step, with no source-jet
matching premise and no global regularity premise. -/
theorem glue_waveSourceFrechetJets {D1 D2 : Set (ℝ × ℝ)} {x : ℝ × ℝ}
    {r1 r2 l1 l2 φ1 φ2 : ℝ × ℝ → ℝ} {Λ : ℝ} {m : ℕ}
    (hD1 : UniqueDiffOn ℝ D1) (hD2 : UniqueDiffOn ℝ D2)
    (hx1 : x ∈ D1) (hx2 : x ∈ D2)
    (hr1 : ContDiffOn ℝ (m+1 : ℕ) r1 D1) (hr2 : ContDiffOn ℝ (m+1 : ℕ) r2 D2)
    (hl1 : ContDiffOn ℝ (m+1 : ℕ) l1 D1) (hl2 : ContDiffOn ℝ (m+1 : ℕ) l2 D2)
    (hp1 : ContDiffOn ℝ (m+1 : ℕ) φ1 D1) (hp2 : ContDiffOn ℝ (m+1 : ℕ) φ2 D2)
    (hrn : r1 x ≠ 0)
    (hR : ∀ j ≤ m+1, iteratedFDerivWithin ℝ j r1 D1 x = iteratedFDerivWithin ℝ j r2 D2 x)
    (hL : ∀ j ≤ m+1, iteratedFDerivWithin ℝ j l1 D1 x = iteratedFDerivWithin ℝ j l2 D2 x)
    (hP : ∀ j ≤ m+1, iteratedFDerivWithin ℝ j φ1 D1 x = iteratedFDerivWithin ℝ j φ2 D2 x) :
    (∀ j ≤ m, iteratedFDerivWithin ℝ j (reg41G D1 r1 φ1) D1 x =
      iteratedFDerivWithin ℝ j (reg41G D2 r2 φ2) D2 x) ∧
    (∀ j ≤ m, iteratedFDerivWithin ℝ j (reg41HL D1 Λ l1 φ1) D1 x =
      iteratedFDerivWithin ℝ j (reg41HL D2 Λ l2 φ2) D2 x) ∧
    (∀ j ≤ m, iteratedFDerivWithin ℝ j (reg41HR Λ l1 r1) D1 x =
      iteratedFDerivWithin ℝ j (reg41HR Λ l2 r2) D2 x) := by
  let T := ℝ × ℝ × ((ℝ × ℝ →L[ℝ] ℝ) × (ℝ × ℝ →L[ℝ] ℝ))
  let Y1 : ℝ × ℝ → T := fun p => (r1 p,l1 p,fderivWithin ℝ r1 D1 p,fderivWithin ℝ φ1 D1 p)
  let Y2 : ℝ × ℝ → T := fun p => (r2 p,l2 p,fderivWithin ℝ r2 D2 p,fderivWithin ℝ φ2 D2 p)
  have hr1' : ContDiffWithinAt ℝ m r1 D1 x := (hr1.of_le (by norm_cast; omega)) x hx1
  have hr2' : ContDiffWithinAt ℝ m r2 D2 x := (hr2.of_le (by norm_cast; omega)) x hx2
  have hl1' : ContDiffWithinAt ℝ m l1 D1 x := (hl1.of_le (by norm_cast; omega)) x hx1
  have hl2' : ContDiffWithinAt ℝ m l2 D2 x := (hl2.of_le (by norm_cast; omega)) x hx2
  have hdR1 : ContDiffWithinAt ℝ m (fderivWithin ℝ r1 D1) D1 x :=
    (hr1.fderivWithin hD1 (by norm_cast)) x hx1
  have hdR2 : ContDiffWithinAt ℝ m (fderivWithin ℝ r2 D2) D2 x :=
    (hr2.fderivWithin hD2 (by norm_cast)) x hx2
  have hdP1 : ContDiffWithinAt ℝ m (fderivWithin ℝ φ1 D1) D1 x :=
    (hp1.fderivWithin hD1 (by norm_cast)) x hx1
  have hdP2 : ContDiffWithinAt ℝ m (fderivWithin ℝ φ2 D2) D2 x :=
    (hp2.fderivWithin hD2 (by norm_cast)) x hx2
  have hY1 : ContDiffWithinAt ℝ m Y1 D1 x := hr1'.prodMk (hl1'.prodMk (hdR1.prodMk hdP1))
  have hY2 : ContDiffWithinAt ℝ m Y2 D2 x := hr2'.prodMk (hl2'.prodMk (hdR2.prodMk hdP2))
  have hY : ∀ j ≤ m, iteratedFDerivWithin ℝ j Y1 D1 x = iteratedFDerivWithin ℝ j Y2 D2 x :=
    glue_prodJets hD1 hD2 hx1 hx2 hr1' hr2' (hl1'.prodMk (hdR1.prodMk hdP1))
      (hl2'.prodMk (hdR2.prodMk hdP2)) (fun j hj => hR j (by omega))
      (glue_prodJets hD1 hD2 hx1 hx2 hl1' hl2' (hdR1.prodMk hdP1) (hdR2.prodMk hdP2)
        (fun j hj => hL j (by omega))
        (glue_prodJets hD1 hD2 hx1 hx2 hdR1 hdR2 hdP1 hdP2
          (glue_fderivJets hD1 hD2 hx1 hx2 hR) (glue_fderivJets hD1 hD2 hx1 hx2 hP)))
  have hYval : Y1 x = Y2 x := by
    have hh := congrArg (fun M => M (fun _ => (0 : ℝ × ℝ))) (hY 0 (by omega))
    simpa only [iteratedFDerivWithin_zero_apply] using hh
  have hru : ContDiffAt ℝ m (fun t : T => t.2.2.1 ((1 : ℝ),0)) (Y1 x) := by fun_prop
  have hrv : ContDiffAt ℝ m (fun t : T => t.2.2.1 ((0 : ℝ),1)) (Y1 x) := by fun_prop
  have hpu : ContDiffAt ℝ m (fun t : T => t.2.2.2 ((1 : ℝ),0)) (Y1 x) := by fun_prop
  have hpv : ContDiffAt ℝ m (fun t : T => t.2.2.2 ((0 : ℝ),1)) (Y1 x) := by fun_prop
  have hri : ContDiffAt ℝ m (fun t : T => (t.1)⁻¹) (Y1 x) := contDiffAt_fst.inv hrn
  have hle : ContDiffAt ℝ m (fun t : T => Real.exp (t.2.1)) (Y1 x) := by fun_prop
  have hsG : ContDiffAt ℝ m (fun t : T => -((2 : ℝ)⁻¹ *
      ((t.2.2.1 (1,0) * t.2.2.2 (0,1) + t.2.2.1 (0,1) * t.2.2.2 (1,0)) * (t.1)⁻¹)))
      (Y1 x) := (contDiffAt_const.mul (((hru.mul hpv).add (hrv.mul hpu)).mul hri)).neg
  have hsL : ContDiffAt ℝ m (fun t : T => -(t.2.2.2 (1,0) * t.2.2.2 (0,1)) +
      Λ / 2 * Real.exp (t.2.1)) (Y1 x) :=
    (hpu.mul hpv).neg.add (contDiffAt_const.mul hle)
  have hsR : ContDiffAt ℝ m (fun t : T => Λ / 2 * (Real.exp (t.2.1) * t.1)) (Y1 x) :=
    contDiffAt_const.mul (hle.mul contDiffAt_fst)
  refine ⟨?_,?_,?_⟩
  · have hh := glue_compositionJets hD1 hD2 hx1 hx2 hY1 hY2 hsG hYval hY
    exact hh
  · have hh := glue_compositionJets hD1 hD2 hx1 hx2 hY1 hY2 hsL hYval hY
    exact hh
  · have hh := glue_compositionJets hD1 hD2 hx1 hx2 hY1 hY2 hsR hYval hY
    exact hh

end CriticalCollapse.B0ChainA
