module

public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.RrChainB

open Set DoubleNull NCData Elem EpsChainB

/-- RR-64-B1, B1-φ, B1-Ωu and B1-uu (RR64B-CLOSE §§4.1–4.5).
At the common boundary of the clipped Region I and the closed strip,
the matching jets from the ambient development agree with those in the
power chart, with the exact Jacobian on the outgoing scalar derivative. -/
theorem rr64B1_matchingJetsInPowerChart {c Λ eps uIn : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hd : cEps c eps ≠ 0) (ha : (cEps c eps)^2 < 1)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) :
    let t := uEps eps
    let I := regionIEps uIn t c Λ eps
    let S := {p : ℝ × ℝ | p ∈ regionIIEps uIn t c Λ eps ∧ p.2 ≤ vCurveEps c Λ eps t}
    let b := 1-(cEps c eps)^2
    let E := (fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)) '' S
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let Ωp := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
    UniqueDiffOn ℝ I → I ⊆ D → UniqueDiffOn ℝ S → S ⊆ D →
    ∀ p ∈ I ∩ S,
      let q := (p.1,negativePowerChart b p.2)
      r (w q) = r p ∧
      partialU E (φ ∘ w) q = partialU I φ p ∧
      partialV E (φ ∘ w) q = (b⁻¹*|p.2|^((cEps c eps)^2))*partialV I φ p ∧
      partialU E (fun z => Real.log (Ωp z)) q = partialU I (fun z => Real.log (Ω z)) p ∧
      partialU E (partialU E (r ∘ w)) q = partialU I (partialU I r) p := by
  intro t I S b E w Ωp hI hID hS hSD p hp q
  have hStrip := Model2.isDoubleNullSolution_mono hSol hSD hS
  have hPower := (firstStripPower_solution_iff hΛ he hd ha 3).2 hStrip
  have hb : 0 < b := sub_pos.mpr ha
  have hNeg : ∀ x ∈ S, x.2 < 0 := firstStrip_negativeOutgoing hΛ he hd
  let F := fun x : ℝ × ℝ => (x.1,negativePowerChart b x.2)
  have hInv (x : ℝ × ℝ) (hx : x ∈ S) : w (F x) = x :=
    Prod.ext rfl (negativePowerChart_inverse hb.ne' (hNeg x hx))
  have hMap : MapsTo w E S := by
    rintro z ⟨x,hx,rfl⟩
    rw [hInv x hx]
    exact hx
  have hq : q ∈ E := ⟨p,hp.2,rfl⟩
  have hU {f : ℝ × ℝ → ℝ} (hf : DifferentiableOn ℝ f D) :
      partialU E (f ∘ w) q = partialU I f p := by
    rw [(firstStripPower_partials hΛ he hd ha hStrip p hp.2
        ((hf p (hSD hp.2)).mono hSD)).1,
      Model2.partialU_subset hSD hS hp.2 (hf p (hSD hp.2)),
      Model2.partialU_subset hID hI hp.1 (hf p (hID hp.1))]
  have hφ := hSol.2.2.2.2.1.differentiableOn (by norm_num)
  have hr := hSol.2.2.2.1
  have hR' := contDiffOn_partialU (n := 3) hr hSol.2.1
  have hV := (firstStripPower_partials hΛ he hd ha hStrip p hp.2
    ((hφ p (hSD hp.2)).mono hSD)).2
  have hbInv : 2*(1/(2*b)) = b⁻¹ := by field_simp
  change partialV E (φ ∘ w) q = (2*(1/(2*b))*|p.2|^((cEps c eps)^2))*partialV S φ p at hV
  rw [hbInv, Model2.partialV_subset hSD hS hp.2 (hφ p (hSD hp.2)),
    ← Model2.partialV_subset hID hI hp.1 (hφ p (hID hp.1))] at hV
  have hEqI : EqOn (partialU I r) (partialU D r) I := fun x hx =>
    Model2.partialU_subset hID hI hx (hr.differentiableOn (by norm_num) x (hID hx))
  have hEqE : EqOn (partialU E (r ∘ w)) (partialU D r ∘ w) E := by
    rintro z ⟨x,hx,rfl⟩
    change partialU E (r ∘ w) (F x) = partialU D r (w (F x))
    rw [hInv x hx, (firstStripPower_partials hΛ he hd ha hStrip x hx
      ((hr.differentiableOn (by norm_num) x (hSD hx)).mono hSD)).1]
    exact Model2.partialU_subset hSD hS hx (hr.differentiableOn (by norm_num) x (hSD hx))
  refine ⟨congrArg r (hInv p hp.2),hU hφ,hV,?_,?_⟩
  · let J := fun v : ℝ => Real.log (b*(-negativePowerChart b⁻¹ v)^(b-1))
    let L := fun z : ℝ × ℝ => Real.log (Ω z)
    have hWneg (z : ℝ × ℝ) (hz : z ∈ E) : (w z).2 < 0 := hNeg (w z) (hMap hz)
    have hJpos (z : ℝ × ℝ) (hz : z ∈ E) : 0 < b*(-(w z).2)^(b-1) :=
      mul_pos hb (Real.rpow_pos_of_pos (neg_pos.mpr (hWneg z hz)) _)
    have hEq : EqOn (fun z => Real.log (Ωp z)) (fun z => (L ∘ w) z - (J ∘ Prod.snd) z) E := by
      intro z hz
      exact Real.log_div (hSol.2.2.2.2.2.1 (w z) (hSD (hMap hz))).ne' (hJpos z hz).ne'
    have hL : DifferentiableOn ℝ L D := (hSol.2.2.1.differentiableOn (by norm_num)).log
      (fun z hz => (hSol.2.2.2.2.2.1 z hz).ne')
    have hqNeg : q.2 < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr (hNeg p hp.2)) _)
    have hJd : DifferentiableAt ℝ J q.2 := by
      have hVp : 0 < -q.2 := neg_pos.mpr hqNeg
      have h := (differentiableAt_id.neg.rpow_const (p := b⁻¹) (Or.inl hVp.ne'))
      have hPow : 0 < (-q.2)^b⁻¹ := Real.rpow_pos_of_pos hVp _
      have hBase : b*((-q.2)^b⁻¹)^(b-1) ≠ 0 :=
        (mul_pos hb (Real.rpow_pos_of_pos hPow _)).ne'
      simpa only [J,negativePowerChart,neg_neg,Pi.neg_apply,id_eq] using
        (((h.rpow_const (p := b-1) (Or.inl hPow.ne')).const_mul b).log
          (by simpa only [Pi.neg_apply,id_eq] using hBase))
    have hSnd : HasFDerivAt Prod.snd (ContinuousLinearMap.snd ℝ ℝ ℝ) q := hasFDerivAt_snd
    have hJf := hJd.hasDerivAt.comp_hasFDerivAt q hSnd
    have hJzero : partialU E (J ∘ Prod.snd) q = 0 := by
      rw [partialU_eq_of_hasFDerivWithinAt hJf.hasFDerivWithinAt (hPower.2.1 q hq)]
      simp
    have hLP : DifferentiableWithinAt ℝ (L ∘ w) E q := by
      have hΩp := hPower.2.2.1.differentiableOn (by norm_num) q hq
      exact ((hΩp.log (hPower.2.2.2.2.2.1 q hq).ne').add
        hJf.differentiableAt.differentiableWithinAt).congr (fun z hz => by
          have h := hEq hz
          change Real.log (Ωp z) = L (w z)-J z.2 at h
          change L (w z) = Real.log (Ωp z)+J z.2
          linarith only [h]) (by
            have h := hEq hq
            change Real.log (Ωp q) = L (w q)-J q.2 at h
            change L (w q) = Real.log (Ωp q)+J q.2
            linarith only [h])
    rw [partialU_congr hEq hq, partialU_sub (hPower.2.1 q hq) hLP hJf.differentiableAt.differentiableWithinAt,
      hJzero,sub_zero]
    exact hU hL
  · rw [partialU_congr hEqE hq,partialU_congr hEqI hp.1]
    have h := hR'.differentiableOn (by norm_num)
    rw [(firstStripPower_partials hΛ he hd ha hStrip p hp.2 ((h p (hSD hp.2)).mono hSD)).1,
      Model2.partialU_subset hID hI hp.1 (h p (hID hp.1)),
      Model2.partialU_subset hSD hS hp.2 (h p (hSD hp.2))]

end CriticalCollapse.RrChainB
