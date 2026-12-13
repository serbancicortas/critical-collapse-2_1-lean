module

public import CriticalCollapse.Proofs.P66ExtA.SourceChartSeam
public import CriticalCollapse.Proofs.NCData.Regions

@[expose] public section
namespace CriticalCollapse.P66ExtA
open Set Filter Topology B0 Elem NCData
set_option autoImplicit false

/-- Proposition 6.5, Steps 2–3 and Proposition 6.6 (TeX L.2668–2688,
L.2789–2793). The perturbed matching label lies strictly between the
background vertex and zero. Consequently the old-coordinate interval of
its entire second strip and outgoing exterior lies in the background
chart whenever the terminal cone follows the incoming cone. -/
theorem sourceChart_perturbedSeamGeometry (n : ℕ) (hn : 4 ≤ n)
    (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ δ > 0, ∀ ε ∈ Ioo (0 : ℝ) δ,
      let b := uEps ε
      let v := vCurveEps (b0c n) Λ ε b
      let V := b0Vchart n v
      b < v ∧ v < 0 ∧ b0VGamma n b < V ∧ V < 0 ∧
      ∀ a V₀ : ℝ, a ≤ b → 0 ≤ V₀ →
        MapsTo (fun t => (b,t)) (Icc V V₀) (b0P n a V₀) := by
  let c := b0c n
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : c ≠ 0 := by
    have h := Elem.b0c_sq_eq n hn
    change c^2 = (2*(n:ℝ)-1)/(2*(n:ℝ)) at h
    intro hz
    rw [hz, zero_pow (by decide : (2:ℕ) ≠ 0)] at h
    exact (div_pos (by linarith : 0 < 2*(n:ℝ)-1) (by positivity : 0 < 2*(n:ℝ))).ne' h.symm
  have hd : ContinuousAt (fun ε : ℝ => 1 / (cEps c ε)^2) 0 := by
    apply continuousAt_const.div (by unfold cEps; fun_prop)
    simpa [cEps] using pow_ne_zero 2 hc
  have hz : ContinuousAt (zEps c) 0 := by
    have he : ContinuousAt (fun ε : ℝ => 1 / (2 * (cEps c ε)^2)) 0 := by
      apply continuousAt_const.div (by unfold cEps; fun_prop)
      simpa [cEps] using mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (pow_ne_zero 2 hc)
    exact continuousAt_const.sub he
  have hCoeff : ContinuousAt (curveCoeffEps c Λ) 0 :=
    (continuousAt_const.rpow hz (Or.inl (by norm_num))).mul
      (continuousAt_const.rpow hd (Or.inl (abs_pos.mpr hΛ.ne).ne'))
  have hU : Tendsto (fun ε => |uEps ε|) (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    simpa only [abs_zero] using (bn01_tendsto_zero.mono_right nhdsWithin_le_nhds).abs
  have hProd : Tendsto (fun ε => curveCoeffEps c Λ ε * |uEps ε|)
      (𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using (hCoeff.tendsto.mono_left nhdsWithin_le_nhds).mul hU
  have hSmall := hProd.eventually (gt_mem_nhds (show (0:ℝ) < 1 from one_pos))
  obtain ⟨d,hd0,hBound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hSmall
  refine ⟨min d 1,lt_min hd0 one_pos,?_⟩
  intro ε hε b v V
  have he1 : ε < 1 := hε.2.trans_le (min_le_right _ _)
  have hb : b < 0 := uEps_neg hε.1
  have hb0 : 0 < |b| := abs_pos.mpr hb.ne
  have hb1 : |b| ≤ 1 := by
    dsimp only [b]
    rw [abs_uEps]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (one_div_pos.mpr hε.1).le)
  have hce : cEps c ε ≠ 0 := mul_ne_zero (sub_ne_zero.mpr he1.ne.symm) hc
  have hv : v < 0 := vCurveEps_neg c Λ ε b hΛ hce hb
  have hK : 0 < curveCoeffEps c Λ ε := by
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  have ha : alphaEps c ε / (cEps c ε)^2 = (cEps c ε)^2+1 := by
    unfold alphaEps
    field_simp
  have hvForm : v = -(curveCoeffEps c Λ ε * (|b|^((cEps c ε)^2+1)*|b|)) := by
    dsimp only [v, vCurveEps, curveCoeffEps]
    rw [ha, show 1+((cEps c ε)^2+1) = ((cEps c ε)^2+1)+1 by ring,
      Real.rpow_add hb0,Real.rpow_one]
    ring
  have hPow : |b|^((cEps c ε)^2+1) ≤ |b| := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hb0 hb1
      (show (1:ℝ) ≤ (cEps c ε)^2+1 by linarith [sq_nonneg (cEps c ε)])
  have hProd1 : curveCoeffEps c Λ ε * |b| < 1 :=
    hBound ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have hLoss := (mul_lt_mul_of_pos_right
    ((mul_le_mul_of_nonneg_left hPow hK.le).trans_lt hProd1) hb0)
  have hbv : b < v := by
    calc
      b = -(1 * |b|) := by simp [abs_of_neg hb]
      _ < -(curveCoeffEps c Λ ε * (|b|^((cEps c ε)^2+1)*|b|)) := by
        rw [← mul_assoc]
        exact neg_lt_neg hLoss
      _ = v := hvForm.symm
  have hLV : b0VGamma n b < V := (b0Vchart_lt_iff (by omega : 1 ≤ n) hb hv).mpr hbv
  have hV : V < 0 := b0Vchart_neg (n := n) hv
  exact ⟨hbv,hv,hLV,hV,fun a V₀ hab _ t ht => ⟨hab,hb,hLV.le.trans ht.1,ht.2⟩⟩

end CriticalCollapse.P66ExtA
