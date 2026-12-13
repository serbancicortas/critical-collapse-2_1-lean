module

public import CriticalCollapse.Proofs.MgEndB.SourceSetMoments

@[expose] public section
namespace CriticalCollapse.MgEndB
open Set MeasureTheory
open scoped ENNReal

/-- Parametric source integration on every measurable radial set. -/
theorem source_set_integral {G wr Xr xi ps gp : ℝ → ℝ} {I : Set ℝ}
    {B R ρ A At Λ δ c4 E S : ℝ}
    (hIm : MeasurableSet I) (hI : I ⊆ Ioc 0 B) (hB : 0 ≤ B)
    (hR : 0 ≤ R) (hIR : ∀ y ∈ I, y ≤ R) (hρ : 0 ≤ ρ) (hS : 0 ≤ S)
    (hwr : ContinuousOn wr I) (hXr : ContinuousOn Xr I) (hxi : ContinuousOn xi I)
    (hps : ContinuousOn ps I) (hgp : ContinuousOn gp I)
    (hiwr : IntervalIntegrable (fun y => y*wr y^2) volume 0 B)
    (hiXr : IntervalIntegrable (fun y => y*Xr y^2) volume 0 B)
    (hixi : IntervalIntegrable (fun y => xi y^2/y) volume 0 B)
    (hEwr : (∫ y in (0:ℝ)..B, y*wr y^2) ≤ E^2)
    (hEXr : (∫ y in (0:ℝ)..B, y*Xr y^2) ≤ S)
    (hExi : (∫ y in (0:ℝ)..B, xi y^2/y) ≤ E^2)
    (hpt : ∀ y ∈ I, y^(1-ρ)*G y^2 ≤
      24*(3+A^2)^2*(A+At)^2*c4^2*y^(2+ρ) +
      96*|Λ|^2*(A+At)^4/δ^2*y^(4+ρ)*wr y^2 + 108*c4^2*y^6*Xr y^2 +
      60*c4^2*y^4*xi y^2 + 60*|Λ|^2*(1+A^2)^2*A^2/δ^2*c4^2*y^6 +
      240*|Λ|^2/δ^2*c4^2*y^10*Xr y^2 + 60*c4^2*y^5*gp y^2 + 240*c4^2*y^3*ps y^2) :
    (∫⁻ y in I, ENNReal.ofReal (y^(1-ρ)*G y^2)) ≤
      ENNReal.ofReal (8*(3+A^2)^2*(A+At)^2*c4^2*R^(3+ρ) +
      96*|Λ|^2*(A+At)^4/δ^2*R^(3+ρ)*E^2 + 108*c4^2*R^5*S +
      60*c4^2*R^5*E^2 + 60*|Λ|^2*(1+A^2)^2*A^2/δ^2*c4^2*R^7 +
      240*|Λ|^2/δ^2*c4^2*R^9*S) +
      ENNReal.ofReal (60*c4^2)*(∫⁻ y in I, ENNReal.ofReal (y^5*gp y^2)) +
      ENNReal.ofReal (240*c4^2)*(∫⁻ y in I, ENNReal.ofReal (y^3*ps y^2)) := by
  classical
  let C : Fin 6 → ℝ := ![24*(3+A^2)^2*(A+At)^2*c4^2,
    96*|Λ|^2*(A+At)^4/δ^2,108*c4^2,60*c4^2,
    60*|Λ|^2*(1+A^2)^2*A^2/δ^2*c4^2,240*|Λ|^2/δ^2*c4^2]
  let f : Fin 6 → ℝ → ℝ := ![fun y => y^(2+ρ),fun y => y^(4+ρ)*wr y^2,
    fun y => y^6*Xr y^2,fun y => y^4*xi y^2,fun y => y^6,fun y => y^10*Xr y^2]
  let M : Fin 6 → ℝ := ![R^(3+ρ)/3,R^(3+ρ)*E^2,R^5*S,R^5*E^2,R^7,R^9*S]
  let H := fun y => ∑ i : Fin 6, C i*f i y
  have hC (i:Fin 6) : 0 ≤ C i := by
    fin_cases i
    · change 0 ≤ 24*(3+A^2)^2*(A+At)^2*c4^2
      positivity
    · change 0 ≤ 96*|Λ|^2*(A+At)^4/δ^2
      positivity
    · change 0 ≤ 108*c4^2
      positivity
    · change 0 ≤ 60*c4^2
      positivity
    · change 0 ≤ 60*|Λ|^2*(1+A^2)^2*A^2/δ^2*c4^2
      positivity
    · change 0 ≤ 240*|Λ|^2/δ^2*c4^2
      positivity
  have hM (i:Fin 6) : 0 ≤ M i := by
    fin_cases i
    · change 0 ≤ R^(3+ρ)/3
      positivity
    · change 0 ≤ R^(3+ρ)*E^2
      positivity
    · change 0 ≤ R^5*S
      positivity
    · change 0 ≤ R^5*E^2
      positivity
    · change 0 ≤ R^7
      positivity
    · change 0 ≤ R^9*S
      positivity
  have hp (p:ℝ) : ContinuousOn (fun y:ℝ => y^p) I :=
    continuousOn_id.rpow_const (fun y hy => Or.inl (hI hy).1.ne')
  have hf (i:Fin 6) : ContinuousOn (f i) I := by
    fin_cases i
    · exact hp _
    · exact (hp _).mul (hwr.pow 2)
    · exact (continuousOn_id.pow 6).mul (hXr.pow 2)
    · exact (continuousOn_id.pow 4).mul (hxi.pow 2)
    · exact continuousOn_id.pow 6
    · exact (continuousOn_id.pow 10).mul (hXr.pow 2)
  have hfn (i:Fin 6) (y:ℝ) (hy:y∈I) : 0 ≤ f i y := by
    have hy0 := (hI hy).1.le
    fin_cases i
    · change 0 ≤ y^(2+ρ)
      positivity
    · change 0 ≤ y^(4+ρ)*wr y^2
      positivity
    · change 0 ≤ y^6*Xr y^2
      positivity
    · change 0 ≤ y^4*xi y^2
      positivity
    · change 0 ≤ y^6
      positivity
    · change 0 ≤ y^10*Xr y^2
      positivity
  have hmi (i:Fin 6) : (∫⁻ y in I, ENNReal.ofReal (f i y)) ≤ ENNReal.ofReal (M i) := by
    fin_cases i
    · have hh := source_set_power (fun y hy => ⟨(hI hy).1,hIR y hy⟩) hR (p := 2+ρ) (by linarith only [hρ])
      rw [show (2+ρ)+1=3+ρ by ring] at hh
      exact hh.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (Real.rpow_nonneg hR _) (by norm_num) (by linarith only [hρ])))
    · simpa [f,M,show (3+ρ)+1=4+ρ by ring] using
        source_set_square hIm hI hB hR hIR (p := 3+ρ) (by linarith only [hρ]) hiwr hEwr
    · have hh := source_set_square hIm hI hB hR hIR (p := 5) (by norm_num) hiXr hEXr
      norm_num only [Real.rpow_ofNat] at hh
      exact hh
    · exact source_set_xi hIm hI hB hR hIR hixi hExi
    · have hh := source_set_power (fun y hy => ⟨(hI hy).1,hIR y hy⟩) hR (p := 6) (by norm_num)
      norm_num only [Real.rpow_ofNat] at hh
      exact hh.trans (ENNReal.ofReal_le_ofReal (div_le_self (pow_nonneg hR 7) (by norm_num)))
    · have hh := source_set_square hIm hI hB hR hIR (p := 9) (by norm_num) hiXr hEXr
      norm_num only [Real.rpow_ofNat] at hh
      exact hh
  have hHn (y:ℝ) (hy:y∈I) : 0 ≤ H y := Finset.sum_nonneg fun i _ => mul_nonneg (hC i) (hfn i y hy)
  have hHc : ContinuousOn H I := continuousOn_finsetSum _ (fun i _ => (hf i).const_mul (C i))
  have hHeq : (∫⁻ y in I, ENNReal.ofReal (H y)) = ∑ i:Fin 6,
      ENNReal.ofReal (C i)*(∫⁻ y in I, ENNReal.ofReal (f i y)) := by
    have he : (∫⁻ y in I, ENNReal.ofReal (H y)) = ∫⁻ y in I,
        ∑ i:Fin 6, ENNReal.ofReal (C i)*ENNReal.ofReal (f i y) := by
      apply setLIntegral_congr_fun hIm
      intro y hy
      dsimp only [H]
      rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hC i) (hfn i y hy))]
      simp only [ENNReal.ofReal_mul (hC _)]
    rw [he,lintegral_finsetSum']
    · simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · intro i _
      exact ((hf i).aestronglyMeasurable (μ := volume) hIm).aemeasurable.ennreal_ofReal.const_mul _
  have hHI : (∫⁻ y in I, ENNReal.ofReal (H y)) ≤ ENNReal.ofReal (∑ i:Fin 6,C i*M i) := by
    rw [hHeq,ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hC i) (hM i))]
    apply Finset.sum_le_sum
    intro i _
    rw [ENNReal.ofReal_mul (hC i)]
    gcongr
    exact hmi i
  have hG : (∫⁻ y in I, ENNReal.ofReal (y^(1-ρ)*G y^2)) ≤
      ∫⁻ y in I, ENNReal.ofReal (H y+60*c4^2*(y^5*gp y^2)+240*c4^2*(y^3*ps y^2)) := by
    apply setLIntegral_mono' hIm
    intro y hy
    apply ENNReal.ofReal_le_ofReal
    convert hpt y hy using 1 <;> simp only [H,C,f,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ] <;> ring
  have h7 := ((continuousOn_id.pow 5).mul (hgp.pow 2)).aestronglyMeasurable (μ := volume) hIm
  have h8 := ((continuousOn_id.pow 3).mul (hps.pow 2)).aestronglyMeasurable (μ := volume) hIm
  change AEStronglyMeasurable (fun y:ℝ => y^5*gp y^2) (volume.restrict I) at h7
  change AEStronglyMeasurable (fun y:ℝ => y^3*ps y^2) (volume.restrict I) at h8
  have hHe := (hHc.aestronglyMeasurable (μ := volume) hIm).aemeasurable.ennreal_ofReal
  have he : (∫⁻ y in I, ENNReal.ofReal (H y+60*c4^2*(y^5*gp y^2)+240*c4^2*(y^3*ps y^2))) =
      (∫⁻ y in I, ENNReal.ofReal (H y))+ENNReal.ofReal (60*c4^2)*(∫⁻ y in I, ENNReal.ofReal (y^5*gp y^2))+
      ENNReal.ofReal (240*c4^2)*(∫⁻ y in I, ENNReal.ofReal (y^3*ps y^2)) := by
    have hh : (∫⁻ y in I, ENNReal.ofReal (H y+60*c4^2*(y^5*gp y^2)+240*c4^2*(y^3*ps y^2))) =
        ∫⁻ y in I, ENNReal.ofReal (H y)+ENNReal.ofReal (60*c4^2)*ENNReal.ofReal (y^5*gp y^2)+
          ENNReal.ofReal (240*c4^2)*ENNReal.ofReal (y^3*ps y^2) := by
      apply setLIntegral_congr_fun hIm
      intro y hy
      have hy0 := (hI hy).1.le
      have hH0 := hHn y hy
      dsimp only
      rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_add (hHn y hy) (by positivity),
        ENNReal.ofReal_mul (by positivity : 0 ≤ 60*c4^2),ENNReal.ofReal_mul (by positivity : 0 ≤ 240*c4^2)]
    rw [hh,lintegral_add_right' _ (h8.aemeasurable.ennreal_ofReal.const_mul _),lintegral_add_left' hHe]
    simp only [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [he] at hG
  have hConst : (∑ i:Fin 6,C i*M i) =
      8*(3+A^2)^2*(A+At)^2*c4^2*R^(3+ρ) + 96*|Λ|^2*(A+At)^4/δ^2*R^(3+ρ)*E^2 +
      108*c4^2*R^5*S + 60*c4^2*R^5*E^2 + 60*|Λ|^2*(1+A^2)^2*A^2/δ^2*c4^2*R^7 + 240*|Λ|^2/δ^2*c4^2*R^9*S := by
    simp only [C,M,Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ]
    ring
  rw [hConst] at hHI
  exact hG.trans (by gcongr)

end CriticalCollapse.MgEndB
