module

public import CriticalCollapse.Proofs.EpsChainA.C2Cone
public import CriticalCollapse.Proofs.EpsChainA.ExteriorRadius
public import CriticalCollapse.Proofs.EpsChainA.GammaLower

@[expose] public section
namespace CriticalCollapse.EpsChainA
open Set MeasureTheory

section
variable {DB DE : Set (ℝ × ℝ)} {O r phi OE rE phiE : ℝ × ℝ → ℝ}
variable {a VC V0 eps Lambda : ℝ} (hVV : VC < V0)
variable (hB : IsDoubleNullSolution 2 Lambda DB O r phi)
variable (hE : IsDoubleNullSolution 2 Lambda DE OE rE phiE)
variable (hconeB : ∀ t ∈ Icc VC V0, (a,t) ∈ DB)
variable (hconeE : ∀ t ∈ Icc VC V0, (a,t) ∈ DE)
variable (hRadius : ∀ t ∈ Icc VC V0, rE (a,t) = r (a,t))
variable (hScalar : ∀ t ∈ Icc VC V0, phiE (a,t) = (1-eps)*phi (a,t))
variable (hPos : ∀ t ∈ Icc VC V0, 0 < partialV DB r (a,t))
variable (hLog0 : Real.log (OE (a,VC)/partialV DE rE (a,VC)) =
  (1-eps)^2*Real.log (O (a,VC)/partialV DB r (a,VC))+eps*(2-eps)*Real.log 2)

include hVV hB hE hconeB hconeE hRadius hScalar hPos hLog0 in
/-- Graph node P:future-non-collapsing-proposition#gamma-formula-on-c-eps
(L2342–2345): C2 Ray-v equations propagate the source matching-point
logarithmic identity over the whole closed barred cone. Both the logarithmic
and multiplicative conclusions are proved, without a C3 future carrier. -/
theorem gammaFormulaOnCEps_exterior_c2 : ∀ t ∈ Icc VC V0,
    Real.log (OE (a,t)/partialV DE rE (a,t)) =
      (1-eps)^2*Real.log (O (a,t)/partialV DB r (a,t))+eps*(2-eps)*Real.log 2 ∧
    OE (a,t)/partialV DE rE (a,t) =
      (2 : ℝ)^(eps*(2-eps))*(O (a,t)/partialV DB r (a,t))^((1-eps)^2) := by
  have hdr : ∀ t ∈ Icc VC V0, partialV DE rE (a,t) = partialV DB r (a,t) := by
    intro t ht
    simpa only [one_mul] using GammaCe.partialV_eq_of_scaled_cone_data hVV hconeB hconeE
      (hB.2.2.2.1.differentiableOn (by norm_num))
      (hE.2.2.2.1.differentiableOn (by norm_num))
      (c := 1) (fun t ht => by simpa only [one_mul] using hRadius t ht) ht
  have hdp : ∀ t ∈ Icc VC V0, partialV DE phiE (a,t) = (1-eps)*partialV DB phi (a,t) :=
    fun t ht => GammaCe.partialV_eq_of_scaled_cone_data hVV hconeB hconeE
      (hB.2.2.2.2.1.differentiableOn (by norm_num))
      (hE.2.2.2.2.1.differentiableOn (by norm_num)) hScalar ht
  have hPosE : ∀ t ∈ Icc VC V0, 0 < partialV DE rE (a,t) := by
    intro t ht
    rw [hdr t ht]
    exact hPos t ht
  let f := fun t => Real.log (OE (a,t)/partialV DE rE (a,t))
  let g := fun t => (1-eps)^2*Real.log (O (a,t)/partialV DB r (a,t))+eps*(2-eps)*Real.log 2
  have hf : ∀ t ∈ Icc VC V0, HasDerivWithinAt f
      ((1-eps)^2*(r (a,t)*(partialV DB phi (a,t))^2/partialV DB r (a,t))) (Icc VC V0) t := by
    intro t ht
    have hh := solution_logGamma_derivative_c2 hE hconeE hPosE ht
    rw [hRadius t ht,hdr t ht,hdp t ht] at hh
    convert hh using 1
    ring
  have hg : ∀ t ∈ Icc VC V0, HasDerivWithinAt g
      ((1-eps)^2*(r (a,t)*(partialV DB phi (a,t))^2/partialV DB r (a,t))) (Icc VC V0) t := by
    intro t ht
    exact ((solution_logGamma_derivative_c2 hB hconeB hPos ht).const_mul ((1-eps)^2)).add_const _
  have hEq : EqOn f g (Icc VC V0) :=
    eq_of_has_deriv_right_eq
      (fun t ht => (hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => (hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
      (fun t ht => (hf t ht).continuousWithinAt) (fun t ht => (hg t ht).continuousWithinAt) hLog0
  intro t ht
  refine ⟨hEq ht,?_⟩
  exact Eps290.gammaScaling_of_log
    (div_pos (hB.2.2.2.2.2.1 _ (hconeB t ht)) (hPos t ht))
    (div_pos (hE.2.2.2.2.2.1 _ (hconeE t ht)) (hPosE t ht)) (hEq ht)

include hVV hB hE hconeB hconeE hRadius hScalar hPos hLog0 in
/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-exterior
(L2353–2354): the actual exterior wave integral in the C2 future class.
The only matching input is the source logarithmic gamma identity at VC;
the complete two-chart predecessor supplies it by restriction. -/
theorem exteriorRadius_integral_c2
    (hClosure : ∀ t ∈ Icc VC V0, (a,t) ∈ closure (interior DE)) :
    ∀ V ∈ Icc VC V0,
      partialU DE rE (a,V) = partialU DE rE (a,VC)+
        ∫ t in VC..V, Lambda/2*(2 : ℝ)^(eps*(2-eps))*
          (O (a,t)/partialV DB r (a,t))^((1-eps)^2)*r (a,t)*partialV DB r (a,t) := by
  have hDrv : ∀ {t}, t ∈ Icc VC V0 → partialV DE rE (a,t) = partialV DB r (a,t) := by
    intro t ht
    simpa only [one_mul] using GammaCe.partialV_eq_of_scaled_cone_data hVV hconeB hconeE
      (hB.2.2.2.1.differentiableOn (by norm_num))
      (hE.2.2.2.1.differentiableOn (by norm_num))
      (c := 1) (fun t ht => by simpa only [one_mul] using hRadius t ht) ht
  have hGamma := gammaFormulaOnCEps_exterior_c2 hVV hB hE hconeB hconeE hRadius hScalar hPos hLog0
  let f := fun t => Lambda/2*(2 : ℝ)^(eps*(2-eps))*
    (O (a,t)/partialV DB r (a,t))^((1-eps)^2)*
      r (a,t)*partialV DB r (a,t)
  have hf : ∀ t ∈ Icc VC V0, f t = Lambda/2*OE (a,t)*rE (a,t) := by
    intro t ht
    have hg := div_pos (hB.2.2.2.2.2.1 (a,t) (hconeB t ht)) (hPos t ht)
    have hrv : 0 < partialV DE rE (a,t) := by
      rw [hDrv ht]
      exact hPos t ht
    have hge := div_pos (hE.2.2.2.2.2.1 (a,t) (hconeE t ht)) hrv
    have hscale := Eps290.gammaScaling_of_log hg hge ((hGamma t ht).1)
    rw [hDrv ht] at hscale
    have hO := (div_eq_iff (hPos t ht).ne').mp hscale
    dsimp only [f]
    rw [hO,hRadius t ht]
    ring
  have hr2 : ContDiffOn ℝ 2 rE DE :=
    hE.2.2.2.1.of_le (by norm_num)
  have hdu := DoubleNull.contDiffOn_partialU (n := 1) hr2 hE.2.1
  have hd : ∀ t ∈ Icc VC V0,
      HasDerivWithinAt (fun y => partialU DE rE (a,y))
        (f t) (Icc VC V0) t := by
    intro t ht
    have hp := hconeE t ht
    have h := GammaCe.trace_hasDerivWithinAt hconeE
      (hdu.differentiableOn (by norm_num) (a,t) hp)
    have hc := DoubleNull.partialU_partialV_comm hr2 hE.2.1 hp (hClosure t ht)
    have hw := (hE.2.2.2.2.2.2 (a,t) hp).2.1
    rw [hf t ht]
    convert h using 1
    linarith
  have hcont : ContinuousOn f (Icc VC V0) := by
    have hp : ContinuousOn (fun t : ℝ => (a,t)) (Icc VC V0) := by fun_prop
    exact ((continuousOn_const.mul (hE.2.2.1.continuousOn.comp hp hconeE)).mul
      (hE.2.2.2.1.continuousOn.comp hp hconeE)).congr (fun t ht => hf t ht)
  intro V hV
  have hsub : Icc VC V ⊆ Icc VC V0 := fun t ht => ⟨ht.1,ht.2.trans hV.2⟩
  have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hV.1
    (fun t ht => ((hd t (hsub ht)).mono hsub).continuousWithinAt)
    (fun t ht => ((hd t (hsub (Ioo_subset_Icc_self ht))).mono hsub).mono_of_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)))
    ((hcont.mono hsub).intervalIntegrable_of_Icc hV.1)
  change partialU DE rE (a,V) = partialU DE rE (a,VC)+
    ∫ t in VC..V, f t
  linarith


include hVV hB hE hconeB hconeE hRadius hScalar hPos hLog0 in
/-- Graph node P:future-non-collapsing-proposition#du-r-epsilon-exterior
(L2353–2354): both source error terms for actual C2 future fields.
Ray-v and the positive radius derivative propagate the two initial lower
bounds. The source size/width and interior error inputs are analytic
restrictions, not assertions of complete predecessor exports. -/
theorem exteriorRadius_estimate_c2
    {s C CI L : ℝ} (ha : a < 0) (ha1 : |a| ≤ 1) (hs : s ≤ 1)
    (hC : 0 ≤ C) (heps : eps ∈ Icc (0 : ℝ) 1)
    (hWidth : V0-VC ≤ L)
    (hr0 : 0 ≤ r (a,VC)) (hg0 : 2 ≤ O (a,VC)/partialV DB r (a,VC))
    (hBackground : ∀ t ∈ Icc VC V0, |r (a,t)| ≤ C*|a| ∧ O (a,t) ≤ C*|a|^s)
    (hInteriorError : |partialU DE rE (a,VC)+1/2| ≤ CI*|a|^2)
    (hClosure : ∀ t ∈ Icc VC V0, (a,t) ∈ closure (interior DE)) :
    ∀ V ∈ Icc VC V0, ∃ eI eE : ℝ,
      partialU DE rE (a,V) = -1/2+
        (∫ t in VC..V, Lambda/2*(2 : ℝ)^(eps*(2-eps))*
          (O (a,t)/partialV DB r (a,t))^((1-eps)^2)*r (a,t)*partialV DB r (a,t))+eI ∧
      |eI| ≤ CI*|a|^2 ∧ partialU DE rE (a,V) = -1/2+eE ∧
      |eE| ≤ (CI+|Lambda| * C^2*L)*|a|^(s+1) := by
  have hR : ∀ t ∈ Icc VC V0, 0 ≤ r (a,t) := by
    have hm : MonotoneOn (fun t => r (a,t)) (Icc VC V0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc VC V0)
        (fun t ht => (GammaCe.trace_hasDerivWithinAt hconeB
          (hB.2.2.2.1.differentiableOn (by norm_num) _ (hconeB t ht))).continuousWithinAt)
        (fun t ht => (GammaCe.trace_hasDerivWithinAt hconeB
          (hB.2.2.2.1.differentiableOn (by norm_num) _ (hconeB t (interior_subset ht)))).mono interior_subset)
        (fun t ht => (hPos t (interior_subset ht)).le)
    exact fun t ht => hr0.trans (hm ⟨le_rfl,hVV.le⟩ ht ht.1)
  have hG := coneGamma_lower_bound (convex_Icc VC V0) ⟨le_rfl,hVV.le⟩
    (fun t ht => div_pos (hB.2.2.2.2.2.1 _ (hconeB t ht)) (hPos t ht))
    (fun t ht => solution_logGamma_derivative_c2 hB hconeB hPos ht)
    (fun t ht => div_nonneg (mul_nonneg (hR t ht) (sq_nonneg _)) (hPos t ht).le)
  have hCI : 0 ≤ CI := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hInteriorError)
    (sq_pos_of_pos (abs_pos.mpr ha.ne))
  have hInt := exteriorRadius_integral_c2 hVV hB hE hconeB hconeE hRadius hScalar hPos hLog0 hClosure
  let eI := partialU DE rE (a,VC)+1/2
  intro V hV
  obtain ⟨eE,hEq,hI,hEbound⟩ := exteriorRadiusTrace_bound ha ha1 hs hC hCI hV hWidth heps.1 heps.2
    (fun t => O (a,t)/partialV DB r (a,t)) (fun t => r (a,t)) (fun t => partialV DB r (a,t))
    (fun t ht => ⟨by linarith only [hg0,hG t ht ht.1],(hPos t ht).le,(hBackground t ht).1,
      by rw [div_mul_cancel₀ _ (hPos t ht).ne']; exact (hBackground t ht).2⟩)
    (show |eI| ≤ CI*|a|^2 from hInteriorError)
  have hActual : partialU DE rE (a,V) = -1/2+
      (∫ t in VC..V, Lambda/2*(2 : ℝ)^(eps*(2-eps))*
        (O (a,t)/partialV DB r (a,t))^((1-eps)^2)*r (a,t)*partialV DB r (a,t))+eI := by
    rw [hInt V hV]
    dsimp only [eI]
    ring
  exact ⟨eI,eE,hActual,hI,hActual.trans hEq,hEbound⟩

end
end CriticalCollapse.EpsChainA
