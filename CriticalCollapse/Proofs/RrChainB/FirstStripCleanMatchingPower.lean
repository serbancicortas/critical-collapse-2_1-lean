module

public import CriticalCollapse.Proofs.RrChainB.FirstStripModelLapseJet
public import CriticalCollapse.Proofs.EpsChainB.FirstStripPowerTransfer
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects

@[expose] public section

namespace CriticalCollapse.RrChainB

open Set NCData Elem EpsChainB GarfExact DoubleNull RrChainC

/-- RR-64-B1 (B1-ΩV), RR64B-CLOSE §4.4. With the exact signed
anomaly derivative, the physical matching-curve remainder and the
Garfinkle cancellation yield the clean outgoing lapse jet in the
power chart of the same ambient solution. -/
theorem rr64B1_cleanMatchingPowerLapse {c Λ eps uIn A M : ℝ}
    (hΛ : Λ < 0) (he : 0 < eps) (hd : cEps c eps ≠ 0) (ha : (cEps c eps)^2 < 1)
    (hA : 0 ≤ A) (hM : (1-(cEps c eps)^2)⁻¹ ≤ M)
    {D : Set (ℝ × ℝ)} {Ω r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ D Ω r φ) :
    let t := uEps eps
    let d := cEps c eps
    let a := d^2
    let b := 1-a
    let m := 1/(2*b)
    let I := regionIEps uIn t c Λ eps
    let S := firstStrip c Λ uIn eps
    let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let E := F '' S
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let L := fun q => Real.log (Ω (w q)/(b*(-(w q).2)^(b-1)))
    UniqueDiffOn ℝ I → I ⊆ D → IsDoubleNullSolution 3 Λ S Ω r φ → S ⊆ D →
    S ⊆ D0 →
    ∀ p ∈ I ∩ S, p.1 < p.2 → |p.1| ≤ 1 → ∀ e H₁ : ℝ,
      H₁ = (b⁻¹*|p.2|^a)*e →
      |partialV I (fun z => Real.log (Ω z)-logLapse d z) p-e| ≤
        A*(|p.1|^(3/2+(a+1)/2-a*(a+1))*|p.2|^(-1/2:ℝ)) →
      |partialV E L (F p)-H₁| ≤ M*(2+A)*|(F p).2|^(m-1)*|p.1|^(-(1/2):ℝ) := by
  intro t d a b m I S F E w L hI hID hStrip hSD hS0 p hp hp' hUone e H₁ hH hErr
  let W := fun z : ℝ × ℝ => Real.log (Ω z)-logLapse d z
  let G := fun q => Real.log (lapse d (w q)/(b*(-(w q).2)^(b-1)))
  let E₀ := F '' D0
  let q := F p
  let U := |p.1|
  let Y := |p.2|
  let V := q.2
  have hb : 0 < b := sub_pos.mpr ha
  have hpb : p.2 < 0 := (hS0 hp.2).2
  have hU : 0 < U := abs_pos.mpr (hp'.trans hpb).ne
  have hY : 0 < Y := abs_pos.mpr hpb.ne
  have hV : |V| = Y^b := by
    dsimp only [V,q,F,negativePowerChart,Y]
    rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hpb.le) _),abs_of_neg hpb]
  have hE₀ : E ⊆ E₀ := image_mono hS0
  have hq : q ∈ E := ⟨p,hp.2,rfl⟩
  have hLogD := hSol.2.2.1.log (fun z hz => (hSol.2.2.2.2.2.1 z hz).ne')
  have hLogG : ContDiffOn ℝ 3 (logLapse d) D0 :=
    (garfExact_lapse_smooth d).1.of_le (by simp)
  have hDI (z : ℝ × ℝ) (hz : z ∈ I) : z ∈ D0 := by
    exact ⟨hz.2.2.1,hz.2.2.2.trans_lt
      (vCurveEps_neg c Λ eps _ hΛ hd (hz.2.1.trans_lt (uEps_neg he)))⟩
  have hW : ContDiffOn ℝ 3 W (D ∩ D0) := (hLogD.mono inter_subset_left).sub (hLogG.mono inter_subset_right)
  have hWI : I ⊆ D ∩ D0 := fun z hz => ⟨hID hz,hDI z hz⟩
  have hWS : S ⊆ D ∩ D0 := fun z hz => ⟨hSD hz,hS0 hz⟩
  have hWp := hW.differentiableOn (by norm_num) p (hWS hp.2)
  have hWchart := (firstStripPower_partials hΛ he hd ha hStrip p hp.2 (hWp.mono hWS)).2
  change partialV E (W ∘ w) q = (2*m*Y^a)*partialV S W p at hWchart
  have hMrel : 2*m = b⁻¹ := by dsimp only [m]; field_simp
  rw [hMrel, Model2.partialV_subset hWS hStrip.2.1 hp.2 hWp,
    ← Model2.partialV_subset hWI hI hp.1 hWp] at hWchart
  have hPower := (firstStripPower_solution_iff hΛ he hd ha 3).2 hStrip
  have hPowerG := (negativePowerChart_solution_iff hb (fun z hz => hz.2) 2).2
    (garfExact_solution d 2 le_rfl)
  have hLg : DifferentiableWithinAt ℝ G E₀ q :=
    (hPowerG.2.2.1.log (fun z hz => (hPowerG.2.2.2.2.2.1 z hz).ne')).differentiableOn
      (by norm_num) q (hE₀ hq)
  have hLl : DifferentiableWithinAt ℝ L E q :=
    (hPower.2.2.1.log (fun z hz => (hPower.2.2.2.2.2.1 z hz).ne')).differentiableOn
      (by norm_num) q hq
  have hEq : EqOn (fun z => L z-G z) (W ∘ w) E := by
    rintro z ⟨x,hx,rfl⟩
    have hx₀ := (hS0 hx).2
    have hw : w (F x) = x := Prod.ext rfl (negativePowerChart_inverse hb.ne' hx₀)
    have hJac : 0 < b*(-x.2)^(b-1) := mul_pos hb (Real.rpow_pos_of_pos (neg_pos.mpr hx₀) _)
    change Real.log (Ω (w (F x))/(b*(-(w (F x)).2)^(b-1))) -
      Real.log (lapse d (w (F x))/(b*(-(w (F x)).2)^(b-1))) = W (w (F x))
    rw [hw,Real.log_div (hSol.2.2.2.2.2.1 x (hSD hx)).ne' hJac.ne',
      Real.log_div (garfExact_lapse_pos d x).1.ne' hJac.ne',lapse,Real.log_exp]
    dsimp only [W]
    ring
  have hJet : partialV E L q - partialV E₀ G q = (b⁻¹*Y^a)*partialV I W p := by
    rw [← Model2.partialV_subset hE₀ hPower.2.1 hq hLg]
    calc
      _ = partialV E (fun z => L z-G z) q :=
        (partialV_sub (hPower.2.1 q hq) hLl (hLg.mono hE₀)).symm
      _ = _ := (partialV_congr hEq hq).trans hWchart
  have hModel := rr64B1_modelPowerLapseJet (c := d) hp' hpb ha
  change |partialV E₀ G q| ≤ (4*m)*|V|^(m-1)*U^(-(1/2):ℝ) at hModel
  have hScale : Y^a*Y^(-1/2:ℝ) = |V|^(m-1) := by
    rw [hV,← Real.rpow_mul hY.le,← Real.rpow_add hY]
    congr 1
    dsimp only [m]
    field_simp [hb.ne']
    dsimp only [b]
    ring
  have hα : -(1/2:ℝ) ≤ 3/2+(a+1)/2-a*(a+1) := by
    have H := mul_nonneg (sub_nonneg.mpr ha.le) (show 0 ≤ a+2 by positivity)
    have ha₀ : 0 ≤ a := sq_nonneg d
    nlinarith only [H,ha₀]
  have hErr' : |(b⁻¹*Y^a)*(partialV I W p-e)| ≤ b⁻¹*A*|V|^(m-1)*U^(-(1/2):ℝ) := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ b⁻¹*Y^a)]
    calc
      _ ≤ (b⁻¹*Y^a)*(A*(U^(3/2+(a+1)/2-a*(a+1))*Y^(-1/2:ℝ))) :=
        mul_le_mul_of_nonneg_left hErr (by positivity)
      _ = b⁻¹*A*(Y^a*Y^(-1/2:ℝ))*U^(3/2+(a+1)/2-a*(a+1)) := by ring
      _ ≤ _ := by
        rw [hScale]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hU hUone hα) (by positivity)
  change |partialV E L q-H₁| ≤ _
  rw [show partialV E L q-H₁ = partialV E₀ G q+(b⁻¹*Y^a)*(partialV I W p-e) by
    change H₁ = (b⁻¹*Y^a)*e at hH
    rw [hH]
    linarith only [hJet]]
  have hFactor : 4*m+b⁻¹*A ≤ M*(2+A) := by
    rw [show 4*m = 2*b⁻¹ by linarith only [hMrel]]
    nlinarith only [hM,mul_nonneg hA (sub_nonneg.mpr hM)]
  exact (abs_add_le _ _).trans ((add_le_add hModel hErr').trans
    (calc
      _ = (4*m+b⁻¹*A)*|V|^(m-1)*U^(-(1/2):ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFactor (by positivity)) (by positivity)))

end CriticalCollapse.RrChainB
