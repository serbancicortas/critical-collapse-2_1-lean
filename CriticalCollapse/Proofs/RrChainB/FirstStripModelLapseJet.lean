module

public import CriticalCollapse.Proofs.RrChainB.FirstStripGarfinkleLapse
public import CriticalCollapse.Proofs.EpsChainB.PowerChartSolution
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

namespace CriticalCollapse.RrChainB

open Set NCData EpsChainB GarfExact

/-- RR-64-B1 (B1-ΩV), RR64B-CLOSE §4.4. The logarithmic model
lapse has the regular outgoing weight as a two-dimensional within-domain
partial. The auxiliary closed interval is in the Garfinkle domain, so
the calculation also applies when the actual strip fibre is a singleton. -/
theorem rr64B1_modelPowerLapseJet {c u v : ℝ} (huv : u < v) (hv : v < 0)
    (ha : c^2 < 1) :
    let b := 1-c^2
    let m := 1/(2*b)
    let P := negativePowerChart b
    let E := (fun p : ℝ × ℝ => (p.1,P p.2)) '' D0
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    let L := fun q => Real.log (lapse c (w q)/(b*(-(w q).2)^(b-1)))
    |partialV E L (u,P v)| ≤ (4*m)*|P v|^(m-1)*|u|^(-(1/2):ℝ) := by
  intro b m P E w L
  have hb : 0 < b := sub_pos.mpr ha
  have hm : 0 < m := by dsimp only [m]; positivity
  have hu : u < 0 := huv.trans hv
  have hIndex : 2*m*(1-c^2) = 1 := by
    change 2*(1/(2*b))*b = 1
    field_simp
  have hmb : b⁻¹ = 2*m := by dsimp only [m]; field_simp
  have hp : (u,v) ∈ D0 := ⟨huv.le,hv⟩
  have hF : (u,P v) ∈ E := ⟨(u,v),hp,rfl⟩
  have hN : ∀ p ∈ D0, p.2 < 0 := fun p hp => hp.2
  have hSol := (negativePowerChart_solution_iff hb hN 2).2 (garfExact_solution c 2 le_rfl)
  have hL := hSol.2.2.1.log (fun p hp => (hSol.2.2.2.2.2.1 p hp).ne')
  have hLd : DifferentiableWithinAt ℝ L E (u,P v) := hL.differentiableOn (by norm_num) _ hF
  have hMono := (negativePowerChart_diffeomorphism hb 1).strictMonoOn
  have hV : P v < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hv) _)
  have hUV : P u < P v := hMono hu hv huv
  let J := Icc (P u) (P v)
  have hMap (W : ℝ) (hW : W ∈ J) : (u,W) ∈ E := by
    have hW₀ := hW.2.trans_lt hV
    let y := negativePowerChart b⁻¹ W
    have hy : y < 0 := neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hW₀) _)
    have hInv : P y = W := by
      simpa only [inv_inv] using negativePowerChart_inverse (inv_ne_zero hb.ne') hW₀
    have hle : P u ≤ P y := by rw [hInv]; exact hW.1
    have hyu := (hMono.le_iff_le hu hy).1 hle
    exact ⟨(u,y),⟨hyu,hy⟩,Prod.ext rfl hInv⟩
  have hTrace := GammaCe.trace_hasDerivWithinAt hMap hLd
  have hEnd : P v ∈ J := ⟨hUV.le,le_rfl⟩
  have hD := hTrace.derivWithin (uniqueDiffOn_Icc hUV _ hEnd)
  let G := fun W => logLapse c (u,outgoingPowerInverse m W)+
    Real.log (2*m*|W|^(2*m-1))
  have hAgree : EqOn (fun W => L (u,W)) G J := by
    intro W hW
    have hW₀ := hW.2.trans_lt hV
    have hWpos : 0 < -W := neg_pos.mpr hW₀
    have heq : (w (u,W)).2 = outgoingPowerInverse m W := by
      change -(-W)^b⁻¹ = -(-W)^(2*m)
      rw [hmb]
    have hΩ : lapse c (w (u,W)) ≠ 0 := (garfExact_lapse_pos c (w (u,W))).1.ne'
    have hJac : (b*(-(w (u,W)).2)^(b-1))⁻¹ = 2*m*|W|^(2*m-1) := by
      simp only [w,negativePowerChart,Prod.snd,neg_neg]
      rw [mul_inv,← Real.rpow_mul hWpos.le,← Real.rpow_neg hWpos.le,hmb,abs_of_neg hW₀]
      congr 2
      nlinarith only [hIndex,show 1-c^2 = b from rfl]
    change Real.log (lapse c (w (u,W))/(b*(-(w (u,W)).2)^(b-1))) =
      logLapse c (u,outgoingPowerInverse m W)+Real.log (2*m*|W|^(2*m-1))
    have hPos : 0 < 2*m*|W|^(2*m-1) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos (abs_pos.mpr hW₀.ne) _)
    rw [div_eq_mul_inv,hJac,Real.log_mul hΩ hPos.ne',
      ← show w (u,W) = (u,outgoingPowerInverse m W) from Prod.ext rfl heq]
    simp only [lapse,Real.log_exp]
  rw [← hD,derivWithin_congr hAgree (hAgree hEnd)]
  exact (rr64B1_garfinkleChartLapse hu hUV hV hm ha.le hIndex hEnd).2

end CriticalCollapse.RrChainB
