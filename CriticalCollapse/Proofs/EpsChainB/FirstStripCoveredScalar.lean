module

public import CriticalCollapse.Proofs.Prio12.FirstStripClosedWaveTraces
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer
public import CriticalCollapse.Proofs.Eps290.Approximate
public import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource
public import CriticalCollapse.Proofs.Riid288.Main
public import CriticalCollapse.Proofs.Prio12.FirstStripWave

@[expose] public section

namespace CriticalCollapse.EpsChainB
open Set NCData Elem

/-- RR-64-B1, RR64B-CLOSE §§3.1 and 3.4. The actual approximate scalar
is C² on the full first-strip power image. On the relatively open
part already covered by the mixed development, the actual error is C²
with unique within-domain derivatives, including at the matching curve. -/
theorem firstStrip_coveredScalarRegularity {c Λ eps uIn : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hIn : uIn < uEps eps)
    (ha₀ : 3/4 ≤ (cEps c eps)^2) (ha : (cEps c eps)^2 < 1)
    {P D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hOpen : ∃ O, IsOpen O ∧ D = O ∩ P) :
    let t := uEps eps
    let d := cEps c eps
    let b := 1-d^2
    let S := {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps t}
    let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
    let E := F '' S
    let T := F '' (S ∩ D)
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let θC := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
      partialV D φ (uCurve d Λ v,v)/partialV D r (uCurve d Λ v,v)
    let φC := fun u => φ (u,vCurve d Λ u)
    let Φ := phiA d Λ θC φC ∘ w
    S ⊆ P →
    (∀ u ∈ Icc uIn t, (u,vCurve d Λ u) ∈ D ∧
      0 < r (u,vCurve d Λ u) ∧ 0 < partialV D r (u,vCurve d Λ u)) →
    UniqueDiffOn ℝ E ∧ UniqueDiffOn ℝ T ∧ T ⊆ closure (interior T) ∧
    ContDiffOn ℝ 2 Φ E ∧
      ContDiffOn ℝ 2 (fun q => φ (w q)-Φ q) T := by
  intro t d b S F E T w θC φC Φ hSub hCurve
  have hce := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have ht := uEps_neg he
  have hb : 0 < b := sub_pos.mpr ha
  have hSN (q : ℝ × ℝ) (hq : q ∈ S) : q.2 < 0 :=
    hq.2.trans_lt (vCurveEps_neg c Λ eps t hΛ hce ht)
  have hEN (q : ℝ × ℝ) (hq : q ∈ E) : q.2 < 0 := by
    obtain ⟨p,hp,rfl⟩ := hq
    exact neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr (hSN p hp)) _)
  have hw : MapsTo w E S := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := hq
    simpa only [w,F,negativePowerChart_inverse hb.ne' (hSN p hp),Prod.eta] using hp
  have hwR : MapsTo w E (regionII d Λ uIn) := fun q hq =>
    Eps290.regionIIEps_mem_regionII ht (hw hq).1 (hSN _ (hw hq))
  have hwDiff : ContDiffOn ℝ 2 w E :=
    contDiffOn_fst.prodMk ((negativePowerChart_contDiffOn b⁻¹ 2).comp contDiffOn_snd hEN)
  have hr : ContDiffOn ℝ 2 r D := hSol.2.2.2.1.of_le (by norm_num)
  obtain ⟨θE,φE,_,_,_,_,hReg,hEq⟩ :=
    Prio12.rr64A_closedWaveTraces hce ha hΛ hIn ht hSol.2.1 hr hSol.2.2.2.2.1 hCurve
  have hΦ : ContDiffOn ℝ 2 Φ E := by
    apply (hReg.comp hwDiff hwR).congr
    intro q hq
    have hp := hw hq
    have hpC : (w q).1 ∈ Icc uIn t ∧ (w q).2 ∈ Icc (vCurve d Λ (w q).1) (vCurve d Λ t) := by
      refine ⟨⟨hp.1.1,hp.1.2.1⟩,?_,?_⟩
      · simpa only [Eps290.vCurveEps_eq_vCurve] using hp.1.2.2.1
      · simpa only [Eps290.vCurveEps_eq_vCurve] using hp.2
    exact (hEq hpC).symm
  obtain ⟨hK,_⟩ := firstStripPower_coefficient_uniform hΛ ha₀ ha
  have hβ := (Riid288.curveC_exponents ha₀ ha).2
  have hβ₁ : 2-alphaC d ≤ 1 := by
    dsimp [d,alphaC]
    nlinarith [sq_nonneg (cEps c eps)]
  have hFull : UniqueDiffOn ℝ E ∧ E ⊆ closure (interior E) := by
    change UniqueDiffOn ℝ (F '' S) ∧ F '' S ⊆ closure (interior (F '' S))
    have hE : F '' S = {p : ℝ × ℝ | uIn ≤ p.1 ∧ p.1 ≤ t ∧
      -((curveCoeffEps c Λ eps)^b*|p.1|^(2-alphaC d)) ≤ p.2 ∧
      p.2 ≤ -((curveCoeffEps c Λ eps)^b*|t|^(2-alphaC d))} :=
      firstStripPower_eq_realFirstStrip hΛ hce ha ht
    rw [hE]
    exact (realFirstStrip_calculus hIn ht hK hβ.1 hβ₁).2.2
  have hTE : T ⊆ E := image_mono inter_subset_left
  have hwT : MapsTo w T D := by
    rintro _ ⟨p,hp,rfl⟩
    simpa only [w,F,negativePowerChart_inverse hb.ne' (hSN p hp.1),Prod.eta] using hp.2
  obtain ⟨O,hO,hD⟩ := hOpen
  have hwCont : Continuous w := continuous_fst.prodMk
    (continuous_snd.neg.rpow_const (fun _ => Or.inr (inv_pos.mpr hb).le)).neg
  have hT : T = E ∩ w ⁻¹' O := by
    ext q
    constructor
    · intro hq
      have hqD := hwT hq
      rw [hD] at hqD
      exact ⟨hTE hq,hqD.1⟩
    · rintro ⟨hqE,hqO⟩
      obtain ⟨p,hp,rfl⟩ := hqE
      have hwp : w (F p) = p := by
        simp only [w,F,negativePowerChart_inverse hb.ne' (hSN p hp),Prod.eta]
      change w (F p) ∈ O at hqO
      rw [hwp] at hqO
      exact mem_image_of_mem F ⟨hp,hD.symm ▸ ⟨hqO,hSub hp⟩⟩
  have hOpenW := hO.preimage hwCont
  have hCl : T ⊆ closure (interior T) := by
    rw [hT,interior_inter,hOpenW.interior_eq]
    intro q hq
    exact hOpenW.closure_inter ⟨hFull.2 hq.1,hq.2⟩
  refine ⟨hFull.1,hT.symm ▸ hFull.1.inter hOpenW,hCl,hΦ,?_⟩
  exact (hSol.2.2.2.2.1.comp (hwDiff.mono hTE) hwT).sub (hΦ.mono hTE)

/-- RR-64-B1, RR64B-CLOSE §3.4. The covered part alone carries the
perturbed error wave equation, with the actual closed matching traces.
The two derivative domains are the physical covered strip and its
power image. -/
theorem firstStrip_coveredWave {c Λ eps uIn : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hIn : uIn < uEps eps)
    (ha₀ : 3/4 ≤ (cEps c eps)^2) (ha : (cEps c eps)^2 < 1)
    {P D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hOpen : ∃ O, IsOpen O ∧ D = O ∩ P) :
    let t := uEps eps
    let d := cEps c eps
    let b := 1-d^2
    let m := 1/(2*b)
    let S := {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps t}
    let B := S ∩ D
    let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
    let T := F '' B
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let θC := fun v => Real.sqrt (r (uCurve d Λ v,v)) *
      partialV D φ (uCurve d Λ v,v)/partialV D r (uCurve d Λ v,v)
    let φC := fun u => φ (u,vCurve d Λ u)
    let Φ := phiA d Λ θC φC ∘ w
    let ψ := fun q => φ (w q)-Φ q
    let rW := r ∘ w
    let φW := φ ∘ w
    let J := fun q : ℝ × ℝ => 2*m*|q.2|^(2*m-1)
    let κ := m*(4:ℝ)^(-2*d^2)*|Λ| *(d^2+2)⁻¹
    let C := fun q : ℝ × ℝ => |q.1|⁻¹*J q+κ*|q.1|^(d^2+1)
    let Fa := fun q : ℝ × ℝ =>
      2*partialU T (partialV T Φ) q-|q.1|⁻¹*partialV T Φ q+C q*partialU T Φ q
    S ⊆ P →
    (∀ u ∈ Icc uIn t, (u,vCurve d Λ u) ∈ D ∧
      0 < r (u,vCurve d Λ u) ∧ 0 < partialV D r (u,vCurve d Λ u)) →
    (∀ q ∈ B, 0 < r q) →
    IsDoubleNullSolution 2 Λ B Ω r φ ∧
    IsDoubleNullSolution 2 Λ T (fun q => Ω (w q)/(b*(-(w q).2)^(b-1))) rW φW ∧
    ContDiffOn ℝ 2 Φ T ∧ ContDiffOn ℝ 2 ψ T ∧
    ∀ q ∈ T,
      2*partialU T (partialV T ψ) q-|q.1|⁻¹*partialV T ψ q+C q*partialU T ψ q =
        -Fa q-(partialU T rW q/rW q+|q.1|⁻¹)*partialV T φW q-
          (partialV T rW q/rW q-2*J q*dvRA d Λ (w q)/|q.1|)*partialU T φW q := by
  intro t d b m S B F T w θC φC Φ ψ rW φW J κ C Fa hSP hCurve hRad
  obtain ⟨_,hT,_,hΦ,hψ⟩ :=
    firstStrip_coveredScalarRegularity hΛ he hIn ha₀ ha hSol hOpen hSP hCurve
  have hb : 0 < b := sub_pos.mpr ha
  have ht := uEps_neg he
  have hc := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have hNeg (p : ℝ × ℝ) (hp : p ∈ B) : p.2 < 0 :=
    hp.1.2.trans_lt (vCurveEps_neg c Λ eps t hΛ hc ht)
  have hNegT (q : ℝ × ℝ) (hq : q ∈ T) : q.1 < 0 ∧ q.2 < 0 := by
    obtain ⟨p,hp,rfl⟩ := hq
    exact ⟨hp.1.1.2.1.trans_lt ht,neg_neg_of_pos
      (Real.rpow_pos_of_pos (neg_pos.mpr (hNeg p hp)) _)⟩
  have hwF {p : ℝ × ℝ} (hp : p ∈ B) : w (F p) = p := by
    simp only [w,F,negativePowerChart_inverse hb.ne' (hNeg p hp),Prod.eta]
  have hw : w '' T = B := by
    rw [show T = F '' B from rfl,Set.image_image]
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      simpa only [Function.comp_apply,hwF hq] using hq
    · intro hp
      exact ⟨p,hp,hwF hp⟩
  have hB : UniqueDiffOn ℝ B := by
    rw [← hw]
    exact (negativePowerChart_nullReparam (inv_pos.mpr hb)
      (fun q hq => (hNegT q hq).2) 2).uniqueDiffOn_image (by norm_num) hT
  have hSolB := Model2.isDoubleNullSolution_mono hSol (inter_subset_right : B ⊆ D) hB
  have hSolT := (negativePowerChart_solution_iff hb hNeg 2).2 hSolB
  have hΦT : ContDiffOn ℝ 2 Φ T := hΦ.mono (image_mono inter_subset_left)
  have hIndex : 2*m*(1-d^2) = 1 := by
    change 2*(1/(2*b))*b = 1
    field_simp
  have hInv : b⁻¹ = 2*m := by
    change b⁻¹ = 2*(1/(2*b))
    field_simp
  have hrW (q : ℝ × ℝ) (hq : q ∈ T) : rW q ≠ 0 :=
    (hRad (w q) (hw ▸ mem_image_of_mem w hq)).ne'
  refine ⟨hSolB,hSolT,hΦT,hψ,?_⟩
  intro q hq
  have H := (Prio12.strip2B_realFirstStripErrorWave hIndex hSolT hΦT hNegT hrW).2 q hq
  have hEq : w q = (q.1,negativePowerChart (2*m) q.2) := by dsimp only [w]; rw [hInv]
  rw [hEq]
  exact H

end CriticalCollapse.EpsChainB
