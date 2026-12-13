module

public import CriticalCollapse.Proofs.FrontierORPH.ExteriorRadius

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.FrontierBNC

open Set B0 B0x287 Elem
open scoped ContDiff

/-- The Hawking mass of every development of the prescribed characteristic
data, at every original (v)-label and every barred (V)-label of the cone. -/
theorem hawkingMassOnCEps (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ C > 0, ∃ U > 0,
    ∀ K > 0, ∃ Vstar > 0,
    ∀ uIn ∈ Ioo (-U) (0 : ℝ), ∀ V0 ∈ Ioc (0 : ℝ) Vstar,
    ∀ (Ω r φ : ℝ × ℝ → ℝ),
    (IsDoubleNullSolution 3 Λ (b0P n uIn V0) Ω r φ ∧
      (∀ k : ℕ,
        ContDiffOn ℝ k (paperLapse n Ω) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D uIn) ∧
        ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D uIn)) ∧
      ∀ u ∈ Ico uIn 0,
        r (u,b0VGamma n u) = 0 ∧
        hawkingMass Λ (b0P n uIn V0) Ω r (u,b0VGamma n u) = 0 ∧
        φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
        partialV (b0P n uIn V0) r (u,b0VGamma n u) /
          (2*(n:ℝ)*|b0VGamma n u|^(2*(n:ℝ)-1)) = 1/2) →
    (∀ p ∈ regionExt uIn V0,
      kappaLN n (b0c n) Λ / 4 * |p.1|^(b0c n^2+2) ≤ partialV (regionExt uIn V0) r p ∧
      0 < kappaLN n (b0c n) Λ / 4 * |p.1|^(b0c n^2+2)) →
    (∀ p ∈ toUV n '' B0.regionII n Λ uIn,
      |r p| ≤ K*|p.1| ∧ Ω p ≤ K*|p.1|^(b0c n^2)) →
    (∀ p ∈ regionExt uIn V0,
      |r p| ≤ K*|p.1| ∧ Ω p ≤ K*|p.1|^(b0c n^2)) →
    ∃ epsCap > 0, ∀ eps ∈ Ioo (0 : ℝ) epsCap,
      let a := uEps eps
      let J := Icc (b0VGamma n a) V0
      let rV := partialV (b0P n uIn V0) r
      let γ := fun V => Ω (a,V) / rV (a,V)
      ∃ R ψ : ℝ → ℝ,
        ContDiffOn ℝ 4 R J ∧
        (∀ V ∈ J, 0 < derivWithin R J V) ∧ R (b0VGamma n a) = 0 ∧
        EqOn R (fun V => r (a,V)) J ∧
        0 < R V0 ∧ ContDiffOn ℝ 3 ψ (Icc 0 (R V0)) ∧
        (∀ V ∈ J, ψ (R V) = (1-eps)*φ (a,V)) ∧
        ∀ (D : Set (ℝ × ℝ)) (OE rE φE : ℝ × ℝ → ℝ),
          IsDevelopment 2 Λ (R V0) ψ D OE rE φE →
          ∃ eIn eOut : ℝ → ℝ,
            (∀ v ∈ Ico a 0,
              let V := b0Vchart n v
              let g := paperLapse n Ω (a,v) /
                partialV (b0D uIn) (fun p => r (toUV n p)) (a,v)
              |eIn v| ≤ C*|a|^(b0c n^2+1) ∧
              hawkingMass Λ D OE rE (0,2*r (a,V)) =
                ((-2+eIn v)/g)*(2:ℝ)^(-eps*(2-eps))*g^(eps*(2-eps))-
                  Λ*(r (a,V))^2+1) ∧
            (∀ V ∈ Icc (b0VC n Λ a) V0,
              |eOut V| ≤ C*|a|^(b0c n^2+1) ∧
              hawkingMass Λ D OE rE (0,2*r (a,V)) =
                ((-2+eOut V)/γ V)*(2:ℝ)^(-eps*(2-eps))*(γ V)^(eps*(2-eps))-
                  Λ*(r (a,V))^2+1) := by
  obtain ⟨C,hC,U,hU,exterior⟩ := FrontierORPH.duREpsilonExterior n hn Λ hΛ
  obtain ⟨UG,hUG,_,geometry⟩ := EpsChainA.nonCollapsingData_canonicalCone n hn Λ hΛ
  refine ⟨4*C,by positivity,min U UG,lt_min hU hUG,?_⟩
  intro K hK
  obtain ⟨W,hW,estimate⟩ := exterior K hK
  refine ⟨min W 1,lt_min hW one_pos,?_⟩
  intro uIn hu V0 hV Ω r φ hB hE hII hExt
  obtain ⟨e₁,he₁,h₁⟩ := estimate uIn
    ⟨(neg_le_neg (min_le_left _ _)).trans_lt hu.1,hu.2⟩
    V0 ⟨hV.1,hV.2.trans (min_le_left _ _)⟩ Ω r φ hB hE hII hExt
  obtain ⟨e₂,he₂,h₂⟩ := geometry uIn
    ⟨(neg_le_neg (min_le_right _ _)).trans_lt hu.1,hu.2⟩
    V0 ⟨hV.1,hV.2.trans (min_le_right _ _)⟩
  refine ⟨min e₁ e₂,lt_min he₁ he₂,?_⟩
  intro eps he a J rV γ
  obtain ⟨haIn,ha,_,_,_,_,hLVC,hVC,_,_⟩ :=
    h₂ eps ⟨he.1,he.2.trans_le (min_le_right _ _)⟩
  obtain ⟨R,ψ,hR,hRp,hR0,hEqR,hRtop,hψ,hψtrace,hError⟩ :=
    h₁ eps ⟨he.1,he.2.trans_le (min_le_left _ _)⟩
  refine ⟨R,ψ,hR,hRp,hR0,hEqR,hRtop,hψ,hψtrace,?_⟩
  change EqOn R (fun V => r (a,V)) J at hEqR
  change ∀ V ∈ J, ψ (R V) = (1-eps)*φ (a,V) at hψtrace
  intro D OE rE φE hDev
  let L := b0VGamma n a
  let VC := b0VC n Λ a
  have hLV : L < V0 := (hLVC.trans hVC).trans hV.1
  have hCone (V : ℝ) (hVj : V ∈ J) : (a,V) ∈ b0P n uIn V0 :=
    ⟨haIn.le,ha,hVj.1,hVj.2⟩
  have hMono := Model2.strictMonoOn_of_derivWithin_pos ordConnected_Icc hR.continuousOn hRp
  have hRange (V : ℝ) (hVj : V ∈ J) : r (a,V) ∈ Icc 0 (R V0) := by
    rw [← show R V = r (a,V) from hEqR hVj]
    exact ⟨hR0 ▸ hMono.monotoneOn (left_mem_Icc.mpr hLV.le) hVj hVj.1,
      hMono.monotoneOn hVj (right_mem_Icc.mpr hLV.le) hVj.2⟩
  have hData (V : ℝ) (hVj : V ∈ J) : ψ (r (a,V)) = (1-eps)*φ (a,V) := by
    rw [← show R V = r (a,V) from hEqR hVj]
    exact hψtrace _ hVj
  have hPos (V : ℝ) (hVj : V ∈ J) : 0 < rV (a,V) := by
    have hd := GammaCe.trace_hasDerivWithinAt hCone
      (hB.1.2.2.2.1.differentiableOn (by norm_num) _ (hCone V hVj))
    change 0 < partialV (b0P n uIn V0) r (a,V)
    rw [← hd.derivWithin (uniqueDiffOn_Icc hLV V hVj),
      ← derivWithin_congr hEqR (hEqR hVj)]
    exact hRp V hVj
  obtain ⟨hPaper,hDV,hMass⟩ := Prio9.bn06_backgroundChart hn hu.2 hV.1 hB.1
  have hInterior := B0ChainB.b0Mono_fromSolution_of_inputs hn hΛ hu.2 hV.1 hB
  have hCentre : HasCenterData (b0D uIn) (phiCenterLog (b0c n))
      (paperLapse n Ω) (fun p => r (toUV n p)) (fun p => φ (toUV n p)) :=
    Prio9.bn06_backgroundCentreData (GtMisc.gt19_solution_two hPaper)
      (fun t ht => (hB.2.2 t ht).1)
      (fun t ht => (hDV (t,t) ⟨ht.1,le_rfl,ht.2⟩).trans (hB.2.2 t ht).2.2.2)
      (fun t ht => (hMass (t,t) ⟨ht.1,le_rfl,ht.2⟩).trans (hB.2.2 t ht).2.1)
      (fun t ht => (hB.2.2 t ht).2.2.1)
      (fun p hp => (hInterior p hp).2.2)
  have hVertex : γ L = 2 := by
    have hp : (a,a) ∈ b0D uIn := ⟨haIn.le,le_rfl,ha⟩
    have hN := hCentre.2 (a,a) hp rfl
    have ho := hN.2.2.2.2.1
    have hr := hN.1
    rw [hDV _ hp] at hr
    change Ω (a,L)/(2*(n:ℝ)*|L|^(2*(n:ℝ)-1)) = 1 at ho
    change rV (a,L)/(2*(n:ℝ)*|L|^(2*(n:ℝ)-1)) = 1/2 at hr
    have hj : 0 < 2*(n:ℝ)*|L|^(2*(n:ℝ)-1) := by
      have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      exact mul_pos (mul_pos (by norm_num) hnR)
        (Real.rpow_pos_of_pos (abs_pos.mpr (b0Vchart_neg ha).ne) _)
    exact (div_eq_iff (hPos L (left_mem_Icc.mpr hLV.le)).ne').2
      (by linarith only [(div_eq_iff hj.ne').1 ho,(div_eq_iff hj.ne').1 hr])
  have hZero : r (a,L) = 0 := (hB.2.2 a ⟨haIn.le,ha⟩).1
  have hFormula := EpsChainA.development_hawkingMass_formula_onCone hLV
    (GtMisc.gt19_solution_two hB.1) hDev hCone hRange hData hPos hVertex hZero
  have hInt := EpsChainA.development_incomingRadius_integral_onCone hLV
    (GtMisc.gt19_solution_two hB.1) hDev hCone hRange hData hPos hVertex hZero
  let err := fun V => partialU D rE (0,2*r (a,V))+1/2
  have hDensity (V : ℝ) (hVj : V ∈ J) :
      Λ/2*(2:ℝ)^(eps*(2-eps))*(γ V)^((1-eps)^2)*r (a,V)*rV (a,V) ≤ 0 := by
    have hr := (hRange V hVj).1
    have hd := (hPos V hVj).le
    have hg := (div_pos (hB.1.2.2.2.2.2.1 _ (hCone V hVj)) (hPos V hVj)).le
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (by linarith) (by positivity)) (Real.rpow_nonneg hg _)) hr) hd
  have nonposIntegral {l b : ℝ} (hlb : l ≤ b) (hl : L ≤ l) (hb : b ≤ V0) :
      (∫ t in l..b, Λ/2*(2:ℝ)^(eps*(2-eps))*(γ t)^((1-eps)^2)*r (a,t)*rV (a,t)) ≤ 0 := by
    have hh := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) (f := fun t =>
      -(Λ/2*(2:ℝ)^(eps*(2-eps))*(γ t)^((1-eps)^2)*r (a,t)*rV (a,t))) hlb
      (fun t ht => neg_nonneg.mpr (hDensity t ⟨hl.trans ht.1,ht.2.trans hb⟩))
    simpa only [intervalIntegral.integral_neg,neg_nonneg] using hh
  have hVCJ : VC ∈ J := ⟨hLVC.le,(hVC.trans hV.1).le⟩
  have hOut (V : ℝ) (hV' : V ∈ Icc VC V0) : |err V| ≤ C*|a|^(b0c n^2+1) := by
    obtain ⟨_,eE,_,_,heq,heE⟩ := hError D OE rE φE hDev V hV'
    have hh : err V = eE := by dsimp [err]; linarith only [heq]
    rwa [hh]
  have hBound (V : ℝ) (hVj : V ∈ J) : |err V| ≤ C*|a|^(b0c n^2+1) := by
    by_cases h : VC ≤ V
    · exact hOut V ⟨h,hVj.2⟩
    · have hvC : V ≤ VC := (lt_of_not_ge h).le
      have hneg : err V ≤ 0 := by
        have hi := nonposIntegral hVj.1 le_rfl hVj.2
        have heq := hInt V hVj
        change partialU D rE (0,2*r (a,V)) = -1/2 +
          (∫ t in L..V, Λ/2*(2:ℝ)^(eps*(2-eps))*(γ t)^((1-eps)^2)*r (a,t)*rV (a,t)) at heq
        dsimp only [err]
        linarith only [heq,hi]
      have hmon : err VC ≤ err V := by
        have hi := nonposIntegral hvC hVj.1 hVCJ.2
        have heq := EpsChainA.development_incomingRadius_between hLV
          (GtMisc.gt19_solution_two hB.1) hDev hCone hRange hData hPos hVertex hZero
          hVj VC ⟨hvC,hVCJ.2⟩
        change partialU D rE (0,2*r (a,VC)) = partialU D rE (0,2*r (a,V)) +
          (∫ t in V..VC, Λ/2*(2:ℝ)^(eps*(2-eps))*(γ t)^((1-eps)^2)*r (a,t)*rV (a,t)) at heq
        dsimp only [err]
        linarith only [heq,hi]
      rw [abs_of_nonpos hneg]
      exact (neg_le_neg hmon).trans ((neg_le_abs _).trans (hOut VC ⟨le_rfl,hVCJ.2⟩))
  have hScaled (V : ℝ) (hVj : V ∈ J) :
      |4*err V| ≤ (4*C)*|a|^(b0c n^2+1) := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 4),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hBound V hVj) (by norm_num)
  refine ⟨fun v => 4*err (b0Vchart n v),fun V => 4*err V,?_,?_⟩
  · intro v hv
    have hn1 : 1 ≤ n := by omega
    have hj : b0Vchart n v ∈ J :=
      ⟨(b0Vchart_le_iff hn1 ha hv.2).2 hv.1,(b0Vchart_neg hv.2).le.trans hV.1.le⟩
    have hq : (a,v) ∈ b0D uIn := ⟨haIn.le,hv.1,hv.2⟩
    have hEq : paperLapse n Ω (a,v) /
        partialV (b0D uIn) (fun p => r (toUV n p)) (a,v) = γ (b0Vchart n v) := by
      rw [hDV _ hq]
      let j := 2*(n:ℝ)*|b0Vchart n v|^(2*(n:ℝ)-1)
      change (Ω (a,b0Vchart n v) / j) / (rV (a,b0Vchart n v) / j) = _
      exact div_div_div_cancel_right₀
        (ne_of_gt ((CovRootA.centreChartJacobian hn hv.2).1)) _ _
    exact ⟨hScaled _ hj,by rw [hEq]; exact hFormula _ hj⟩
  · intro V hV'
    exact ⟨hScaled V ⟨hLVC.le.trans hV'.1,hV'.2⟩,
      hFormula V ⟨hLVC.le.trans hV'.1,hV'.2⟩⟩

end CriticalCollapse.FrontierBNC
