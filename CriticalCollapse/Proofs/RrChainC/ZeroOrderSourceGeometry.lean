module

public import CriticalCollapse.Proofs.RrChainC.WeightContract
public import CriticalCollapse.Proofs.RrChainC.ZeroOrderAssembly
public import CriticalCollapse.Proofs.RrChainA.SourceComparisons
public import CriticalCollapse.Proofs.RrChainD.Transport

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Elem NCData Rrx294 GammaCe RrChainA

/-- Graph node STRIP2-Z0 (STRIP2-CLOSE L.54--62): every required
incoming power differs from its background exponent by a factor at most
four throughout the actual logarithmic strip width. -/
theorem strip2Z0_sourcePower {n : ℕ} {c eps U : ℝ} (hn : 4 ≤ n)
    (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (heps : 0 < eps) (heps1 : eps ≤ 1/16)
    (hTU : |uEps eps| ≤ U) (hU1 : U ≤ 1) (b : ℝ) :
    U^(c^2+b) ≤ U^((cEps c eps)^2+b) ∧
    U^((cEps c eps)^2+b) ≤ 4*U^(c^2+b) := by
  have hp := rrP_sourceParameterBounds hn hc
  have hs := rrP_parameterShifts hp.1 hp.2 heps.le heps1
  have H := rr64bW_shiftedPower
    ((abs_pos.mpr (uEps_neg heps).ne).trans_le hTU) hU1
    (sub_nonneg.mpr hs.2.2.2.2.1) hs.2.2.1 (rrP_logWidth heps hTU hU1)
    (b := c^2+b)
  have he : c^2+b-(c^2-(cEps c eps)^2) = (cEps c eps)^2+b := by ring
  have he4 : Real.exp (2*Real.log 2) = (4 : ℝ) := by
    rw [two_mul,Real.exp_add,Real.exp_log (by norm_num)]
    norm_num
  simpa only [he,he4] using H

/-- Graph node STRIP2-Z0 (STRIP2-CLOSE L.54--62): the actual
incoming null edge belongs to the closed first strip, including the
epsilon-curve endpoint. -/
theorem strip2Z0_incomingInFirstStrip {c Λ eps uIn u : ℝ}
    (hΛ : Λ < 0) (hce : cEps c eps ≠ 0) (heps : 0 < eps)
    (hu : u ∈ Icc uIn (uEps eps)) :
    (u,epsilonSeam c Λ eps) ∈ firstStrip c Λ uIn eps := by
  have he := uEps_neg heps
  have hu0 := hu.2.trans_lt he
  have hm := rr64bW_curveStrictMono hΛ hce
  have hcurve : vCurveEps c Λ eps u ≤ vCurveEps c Λ eps (uEps eps) :=
    hm.monotoneOn hu0.le he.le hu.2
  exact ⟨⟨hu.1,hu.2,hcurve,(vCurveEps_neg c Λ eps _ hΛ hce he).le⟩,le_rfl⟩

/-- Graph node STRIP2-Z0 (source incoming characteristic datum):
equality of radius traces in the two outgoing charts identifies their
frozen u derivatives, including the two edge endpoints. -/
theorem strip2Z0_incomingPartial {D E : Set (ℝ × ℝ)}
    {r s : ℝ × ℝ → ℝ} {a b v w u : ℝ} (hab : a < b)
    (hD : ∀ x ∈ Icc a b, (x,v) ∈ D)
    (hE : ∀ x ∈ Icc a b, (x,w) ∈ E)
    (hr : DifferentiableOn ℝ r D) (hs : DifferentiableOn ℝ s E)
    (hdata : ∀ x ∈ Icc a b, s (x,w) = r (x,v)) (hu : u ∈ Icc a b) :
    partialU E s (u,w) = partialU D r (u,v) := by
  have hd := (hr _ (hD u hu)).hasFDerivWithinAt.comp_hasDerivWithinAt u
    (((hasDerivAt_id u).prodMk (hasDerivAt_const u v)).hasDerivWithinAt) hD
  have he := (hs _ (hE u hu)).hasFDerivWithinAt.comp_hasDerivWithinAt u
    (((hasDerivAt_id u).prodMk (hasDerivAt_const u w)).hasDerivWithinAt) hE
  exact (uniqueDiffOn_Icc hab u hu).eq_deriv _ he (hd.congr_of_mem hdata hu)

/-- Graph node STRIP2-Z0 (STRIP2-CLOSE L.54--62): the source
V-seam width supplies the exact integrated-power bound needed by radius
transport; the coefficient depends only on the pre-epsilon width constant. -/
theorem strip2Z0_sourceWidth {n : ℕ} {c eps T U W K : ℝ}
    (hn : 4 ≤ n) (hc : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)))
    (heps : 0 < eps) (heps1 : eps ≤ 1/16)
    (hT : T = |uEps eps|) (hTU : T ≤ U) (hU1 : U ≤ 1)
    (hW : 0 ≤ W) (hK : 0 ≤ K)
    (hwidth : W ≤ K*T^(((cEps c eps)^2+2)/(2*(n : ℝ)))) :
    W^((2*(n : ℝ)-1)+1) ≤ (4*K^(2*(n : ℝ)))*U^(c^2+2) := by
  have hT0 : 0 < T := hT.symm ▸ abs_pos.mpr (uEps_neg heps).ne
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 2*(n : ℝ) ≠ 0 := by positivity
  have he : ((cEps c eps)^2+2)/(2*(n : ℝ))*(2*(n : ℝ)) = (cEps c eps)^2+2 := by field_simp
  have hshift := (strip2Z0_sourcePower hn hc heps heps1 (hT ▸ hTU) hU1 2).2
  calc
    _ = W^(2*(n : ℝ)) := by congr 1; ring
    _ ≤ (K*T^(((cEps c eps)^2+2)/(2*(n : ℝ))))^(2*(n : ℝ)) :=
      Real.rpow_le_rpow hW hwidth (by positivity)
    _ = K^(2*(n : ℝ))*T^((cEps c eps)^2+2) := by
      rw [Real.mul_rpow hK (Real.rpow_nonneg hT0.le _),← Real.rpow_mul hT0.le,he]
    _ ≤ K^(2*(n : ℝ))*U^((cEps c eps)^2+2) := by gcongr
    _ ≤ K^(2*(n : ℝ))*(4*U^(c^2+2)) := mul_le_mul_of_nonneg_left hshift (by positivity)
    _ = _ := by ring

/-- Graph node STRIP2-Z0 (STRIP2-CLOSE L.54--62): inversion of the
full approximate coefficient comparison and the cutoff factor converts
both coefficient rows to the background power convention. -/
theorem strip2Z0_sourceCoefficients {U a ae w g rv B A : ℝ}
    (hU : 0 < U) (hw : 0 < w) (hB : 0 < B) (hA : 0 < A)
    (hBA : B ≤ A) (hBA4 : 4*B ≤ A)
    (hshift : U^a ≤ U^ae ∧ U^ae ≤ 4*U^a)
    (hg : B⁻¹*w ≤ U^ae/g ∧ U^ae/g ≤ B*w)
    (hr : B⁻¹*w ≤ rv ∧ rv ≤ B*w) :
    w/A ≤ rv ∧ rv ≤ A*w ∧
    U^a/(A*w) ≤ g ∧ g ≤ A*U^a/w := by
  have hnum : 0 < U^ae := Real.rpow_pos_of_pos hU _
  have hy : 0 < U^ae/g := (mul_pos (inv_pos.mpr hB) hw).trans_le hg.1
  have hgp : 0 < g := by
    rcases div_pos_iff.mp hy with h | h
    · exact h.2
    · exact False.elim ((not_lt_of_ge hnum.le) h.1)
  have hlo : w ≤ B*(U^ae/g) := by
    have H := mul_le_mul_of_nonneg_left hg.1 hB.le
    simpa only [← mul_assoc,mul_inv_cancel₀ hB.ne',one_mul] using H
  have hhi : U^ae ≤ B*w*g := (div_le_iff₀ hgp).mp hg.2
  have hlo' : w*g ≤ B*U^ae := by
    have H := (mul_le_mul_of_nonneg_right hlo hgp.le)
    simpa only [mul_assoc,div_mul_cancel₀ _ hgp.ne'] using H
  refine ⟨?_,hr.2.trans (mul_le_mul_of_nonneg_right hBA hw.le),?_,?_⟩
  · have H : w/A ≤ B⁻¹*w := by
      simpa only [div_eq_mul_inv,mul_comm] using
        mul_le_mul_of_nonneg_right (inv_anti₀ hB hBA) hw.le
    exact H.trans hr.1
  · apply (div_le_iff₀ (mul_pos hA hw)).mpr
    calc
      U^a ≤ U^ae := hshift.1
      _ ≤ B*w*g := hhi
      _ ≤ g*(A*w) := by nlinarith only [mul_le_mul_of_nonneg_right hBA (mul_nonneg hw.le hgp.le)]
  · apply (le_div_iff₀ hw).mpr
    calc
      g*w = w*g := mul_comm _ _
      _ ≤ B*U^ae := hlo'
      _ ≤ B*(4*U^a) := mul_le_mul_of_nonneg_left hshift.2 hB.le
      _ ≤ A*U^a := by nlinarith only [mul_le_mul_of_nonneg_right hBA4 (Real.rpow_nonneg hU.le a)]

end CriticalCollapse.RrChainC
