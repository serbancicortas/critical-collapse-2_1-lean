module

public import CriticalCollapse.Proofs.BnChainA.CommonCoordinate
public import CriticalCollapse.Proofs.NCData.Regions
public import CriticalCollapse.Proofs.Prio18.Interfaces

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.BnChainC

open Set

/-- Graph nodes BNCD-THM and BNC-D (BNCD-CLOSE §3.6): the literal
second-strip interface in the fixed BNC-01 chart stays a positive
compact-parameter distance past the corner. Consequently the closed
second strip and exterior stay outside a common centre neighbourhood.
The order threshold is the one from the source region decomposition. -/
theorem bncdThm_actual_late_width {n : ℕ} (hn : 4 ≤ n)
    {Λ uIn vStar εa εb : ℝ} (hΛ : Λ < 0) (huIn : uIn < 0) (hvStar : vStar < 0)
    (ha : 0 < εa) (hb : εb < 1)
    (hCone : εb < Elem.eps1 uIn) (huSmall : -1 < uIn)
    (hChart : Elem.uEps εa ≤ vStar)
    (hOrder : ∀ ε ∈ Icc εa εb, |uIn| <
      (NCData.curveCoeffEps (Elem.b0c n) Λ ε) ^
        (-(1 / ((NCData.cEps (Elem.b0c n) ε) ^ 2 + 1)))) :
    ∃ δ > 0, ∀ ε ∈ Icc εa εb, ∀ p : ℝ × ℝ,
      p.1 ≤ Elem.uEps ε →
      BnChainA.bnc01CommonCoordinate n vStar
        (coordV n (vCurve ((1-ε)*Elem.b0c n) Λ (Elem.uEps ε))) ≤ p.2 →
      δ < p.2-p.1 := by
  let J := Icc εa εb
  let c := Elem.uEps
  let v := fun ε => vCurve ((1-ε)*Elem.b0c n) Λ (c ε)
  let H := BnChainA.bnc01CommonCoordinate n vStar
  let s := fun ε => H (coordV n (v ε))
  have hn₁ : 1 ≤ n := by omega
  have hcn := Elem.b0Par_c_pos n hn
  have hc : ContinuousOn c J := Elem.bn01_continuousOn.mono (fun _ hε => ha.trans_le hε.1)
  have hH := BnChainA.bnc01_common_smooth hn₁ hvStar
  have hV : ContinuousOn (fun ε => coordV n (v ε)) J :=
    (Prio18.bnc02_interfaces hcn.ne' hΛ.ne ha hb n).2
  have hs : ContinuousOn s J :=
    hH.1.continuous.comp_continuousOn hV
  have gap (ε : ℝ) (hε : ε ∈ J) : c ε < s ε := by
    have hε0 := ha.trans_le hε.1
    have hc0 : c ε < 0 := Elem.uEps_neg hε0
    have hu : uIn < c ε :=
      ((Elem.bn01_between_iff huIn huSmall hε0).mpr (hε.2.trans_lt hCone)).1
    have hcoeff : NCData.cEps (Elem.b0c n) ε ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr (hε.2.trans_lt hb).ne') hcn.ne'
    have hvEq : v ε = NCData.vCurveEps (Elem.b0c n) Λ ε (c ε) := by
      simp [v,vCurve,NCData.vCurveEps,NCData.cEps,NCData.zEps,NCData.alphaEps,zC,alphaC,neg_mul]
    have hc_v : c ε < v ε := by
      rw [hvEq]
      exact NCData.vCurveEps_gt_u_onInterval hΛ hcoeff huIn hc0 (hOrder ε hε)
        (c ε) ⟨hu.le,le_rfl⟩
    have hv0 : v ε < 0 := by
      rw [hvEq]
      exact NCData.vCurveEps_neg _ _ _ _ hΛ hcoeff hc0
    have hchart : c ε ≤ vStar :=
      (Elem.bn01_strictAntiOn.antitoneOn ha hε0 hε.1).trans hChart
    have hid : H (B0.b0Vchart n (c ε)) = c ε :=
      BnChainA.bnc01_common_centre hn₁ hvStar hchart
    have hlt := hH.2.1 ((B0.b0Vchart_lt_iff hn₁ hc0 hv0).2 hc_v)
    change H (B0.b0Vchart n (c ε)) < s ε at hlt
    rwa [hid] at hlt
  rcases J.eq_empty_or_nonempty with hJ | hJ
  · exact ⟨1,zero_lt_one,fun ε hε => by change ε ∈ J at hε; simp [hJ] at hε⟩
  obtain ⟨ε₀,hε₀,hMin⟩ := isCompact_Icc.exists_isMinOn hJ (hs.sub hc)
  refine ⟨(s ε₀-c ε₀)/2,by linarith [gap ε₀ hε₀],?_⟩
  intro ε hε p hp₁ hp₂
  have hinc := (hMin hε).trans (sub_le_sub hp₂ hp₁)
  change s ε₀ - c ε₀ ≤ p.2 - p.1 at hinc
  linarith [gap ε₀ hε₀]

end CriticalCollapse.BnChainC
