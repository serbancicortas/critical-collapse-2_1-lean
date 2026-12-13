module

public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate
public import CriticalCollapse.Proofs.Gcc258.Data

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set B0 BnChainA DoubleNull Gcc258 Geom LocRi191

/-- STRIP2-B (STRIP2-CLOSE §2.10 and Definition 6.1). In the common
mixed development, the outgoing radius, scalar and lapse pull back to
the prescribed physical (V) data on the entire closed exterior
outgoing interval. The inverse Jacobian inside the mixed lapse datum
cancels the forward Jacobian on that interval, including at zero and the top endpoint. -/
theorem strip2B_commonExteriorTrace {n : ℕ} (hn : 1 ≤ n)
    {Λ uIn t v vStar V0 : ℝ} (htv : t < v) (hv : v ≤ vStar)
    (hStar : vStar < 0) (hV0 : 0 ≤ V0)
    (a G R P : ℝ → ℝ)
    (hG : ∀ w ∈ Icc (b0Vchart n v) V0, 0 < G w) :
    let H := bnc01CommonCoordinate n vStar
    let F := Function.invFunOn H (Icc (b0VGamma n t) V0)
    let X := H V0
    let XL := fun x => (R (F x), Real.log (derivWithin F (Icc t X) x * G (F x)), P (F x))
    ∀ (d : BackwardDevelopment 3 Λ (kM uIn t X) (dataM uIn t X) centerLine a
      (fun p => Real.exp (mixedDatum t a XL p).2.1)
      (fun p => (mixedDatum t a XL p).1) (fun p => (mixedDatum t a XL p).2.2)),
    ∀ w ∈ Icc (b0Vchart n v) V0,
      d.lapse (t,H w) * derivWithin H (Icc (b0Vchart n v) V0) w = G w ∧
      d.radius (t,H w) = R w ∧ d.scalar (t,H w) = P w := by
  intro H F X XL d w hw
  have ht0 : t < 0 := htv.trans (hv.trans_lt hStar)
  have hv0 : v < 0 := hv.trans_lt hStar
  have hStart : H (b0VGamma n t) = t :=
    bnc01_common_centre hn hStar (htv.le.trans hv)
  have htV : b0VGamma n t < V0 := (b0Vchart_neg ht0).trans_le hV0
  have hFull : IsIncrDiffeoOn 4 H F (Icc (b0VGamma n t) V0)
      (Icc (H (b0VGamma n t)) X) :=
    (bnc01_common_compact_charts hn hStar htV).1
  rw [hStart] at hFull
  have hSub : Icc (b0Vchart n v) V0 ⊆ Icc (b0VGamma n t) V0 :=
    Icc_subset_Icc ((b0Vchart_le_iff hn ht0 hv0).2 htv.le) le_rfl
  have hFullw := hSub hw
  have hImage := hFull.mapsTo hFullw
  have hData : (t,H w) ∈ dataM uIn t X := Or.inr ⟨rfl,hImage.1,hImage.2⟩
  have hInverse : F (H w) = w := hFull.leftInvOn hFullw
  have hReciprocal := hFull.derivWithin_inv_mul (by norm_num : 1 ≤ 4) hFullw
  have hDeriv : derivWithin H (Icc (b0Vchart n v) V0) w =
      derivWithin H (Icc (b0VGamma n t) V0) w :=
    derivWithin_subset hSub (uniqueDiffOn_Icc ((b0Vchart_neg hv0).trans_le hV0) w hw)
      (hFull.contDiffOn.differentiableOn (by norm_num) w hFullw)
  have hPositive : 0 < derivWithin F (Icc t X) (H w) * G w :=
    mul_pos (hFull.symm.derivWithin_pos (by norm_num : 1 ≤ 4) hImage) (hG w hw)
  have hLapse := d.data.1 hData
  have hRadius := d.data.2.1 hData
  have hScalar := d.data.2.2 hData
  change d.lapse (t,H w) = Real.exp ((mixedDatum t a XL (t,H w)).2.1) at hLapse
  change d.radius (t,H w) = (mixedDatum t a XL (t,H w)).1 at hRadius
  change d.scalar (t,H w) = (mixedDatum t a XL (t,H w)).2.2 at hScalar
  simp only [mixedDatum,ite_true,XL,hInverse] at hLapse hRadius hScalar
  refine ⟨?_,hRadius,hScalar⟩
  rw [hLapse,Real.exp_log hPositive,hDeriv,mul_right_comm,hReciprocal,one_mul]

end CriticalCollapse.RrChainC
