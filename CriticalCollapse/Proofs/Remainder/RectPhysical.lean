module

public import CriticalCollapse.Proofs.Remainder.RectSourceChart
public import CriticalCollapse.Proofs.Remainder.RectCoveringChart
public import CriticalCollapse.Proofs.P66ExtB.SourceBackgroundJacobian
public import CriticalCollapse.Proofs.P66ExtA.UniformSmallness

@[expose] public section
namespace CriticalCollapse.Remainder
open Set B0 B0x287 Elem NCData P51x289 P66ExtA
open scoped ContDiff

private theorem exterior_source_slice (n : ℕ) (hn : 4 ≤ n) {Λ a V₀ ε₀ : ℝ}
    (hΛ : Λ < 0) (ha : a < 0) (hV₀ : 0 < V₀) (hε₀ : 0 < ε₀)
    (haP : |a| < b0K n Λ ^ (-(1 / (b0c n ^ 2 + 1)))) :
    let lo := fun ε => b0Vchart n (vCurveEps (b0c n) Λ ε (uEps ε))
    ∃ θ > 0, θ ≤ ε₀ ∧ ∀ ε ∈ Ioo 0 θ,
      lo ε < 0 ∧ MapsTo (fun v => (uEps ε,v)) (Icc (lo ε) V₀) (b0P n a V₀) := by
  intro lo
  have hbase : |a| < (curveCoeffEps (b0c n) Λ 0) ^ (-(1 / (b0c n ^ 2 + 1))) := by
    simpa [curveCoeffEps,zEps,cEps,b0K,b0z] using haP
  obtain ⟨σ,hσ,hOrder⟩ := exists_smallEps_orderCutoff hΛ (b0Par_c_pos n hn).ne' hbase
  obtain ⟨θ,hθ,hCut⟩ :=
    cutoff_uniform_threshold (abs_pos.mpr ha.ne) (lt_min hε₀ hσ)
  refine ⟨θ,hθ.1,hθ.2.trans ((min_le_left _ _).trans (min_le_left _ _)),?_⟩
  intro ε hε
  obtain ⟨hεmin,_,hAbs⟩ := hCut ε hε
  have heNeg := uEps_neg hε.1
  have hae : a < uEps ε := by
    rw [abs_of_neg heNeg,abs_of_neg ha] at hAbs
    linarith
  obtain ⟨hce,hs⟩ := hOrder ε hε.1 (hεmin.2.trans_le (min_le_right _ _))
  have hve := vCurveEps_neg (b0c n) Λ ε (uEps ε) hΛ hce heNeg
  have hgt := vCurveEps_gt_u_onInterval hΛ hce ha heNeg hs (uEps ε) ⟨hae.le,le_rfl⟩
  refine ⟨b0Vchart_neg hve,?_⟩
  intro v hv
  have hLo := (b0Vchart_le_iff (by omega : 1 ≤ n) heNeg hve).2 hgt.le
  exact ⟨hae.le,heNeg,hLo.trans hv.1,hv.2⟩

/-- Graph node EXT-RECT (EXTE-CLOSE §2 and review C1) for every
compatible classical B0 background with the Proposition 5.1 exterior
limit. It proves the inverse-chart and common-width conclusions using
P66-JAC and COV-KAPPA on the same prescribed chart. The D6 cutoffs are
the original ones determined before choosing a restricted cone or
epsilon. The epsilon coordinate domain keeps the full transformed width. -/
theorem extRect_on_physical_background (n : ℕ) (hn : 4 ≤ n) (Λ C_H : ℝ)
    (hΛ : Λ < 0) (hCH : 1 ≤ C_H) :
    let κ := kappaLN n (b0c n) Λ
    let q := b0c n^2
    ∃ U Vstar CE : ℝ, 0 < U ∧ 0 < Vstar ∧ 0 < CE ∧
    ∀ a₀ V₀ : ℝ, a₀ < 0 → |a₀| ≤ U → V₀ ∈ Ioc 0 Vstar →
    ∀ (Ω r φ : ℝ × ℝ → ℝ),
      (IsDoubleNullSolution 3 Λ (b0P n a₀ V₀) Ω r φ ∧
       (∀ k : ℕ, ContDiffOn ℝ k (paperLapse n Ω) (b0D a₀) ∧
         ContDiffOn ℝ k (fun p => r (toUV n p)) (b0D a₀) ∧
         ContDiffOn ℝ k (fun p => φ (toUV n p)) (b0D a₀)) ∧
       ∀ u ∈ Ico a₀ 0,
         r (u,b0VGamma n u) = 0 ∧
         hawkingMass Λ (b0P n a₀ V₀) Ω r (u,b0VGamma n u) = 0 ∧
         φ (u,b0VGamma n u) = -b0c n * Real.log (-u) ∧
         partialV (b0P n a₀ V₀) r (u,b0VGamma n u) /
           (2 * (n : ℝ) * |b0VGamma n u|^(2 * (n : ℝ)-1)) = 1/2) →
    ∀ (B : ExteriorBackground 3 n Λ κ C_H a₀) (L : ExteriorAuxiliaryFamily B V₀),
      localCkLimit 3 a₀ V₀ L.lapse Ω → localCkLimit 4 a₀ V₀ L.radius r →
      localCkLimit 3 a₀ V₀ L.scalar φ →
    let κ₁ := min 1 (κ/(2 * CE)) * (4:ℝ)^(-(q+2))
    let VSharp := min (κ₁ * V₀/2) V₀
    let VFlat := VSharp/2
    let r₀ := r (a₀,VFlat)
    let ρstar := fun u => r (u,0)
    let vstar := fun u => 2 * ρstar u
    let rIn := fun u => r (u,VFlat)
    let lo := fun ε => b0Vchart n (vCurveEps (b0c n) Λ ε (uEps ε))
    let F := fun ε v => ∫ t in (0:ℝ)..v,
      (2 * |Elem.uEps ε|^q/
        (Ω (Elem.uEps ε,t)/derivWithin (fun w => r (Elem.uEps ε,w)) (Icc (lo ε) V₀) t))^(ε * (2-ε))
    let T := fun ε => F ε V₀
    let V := fun ε => Function.invFunOn (F ε) (Icc (lo ε) V₀)
    0 < VSharp ∧ VSharp ≤ min 1 V₀ ∧
    VSharp = κ₁ * V₀/2 ∧ VFlat = VSharp/2 ∧ VFlat ∈ Ioo 0 V₀ ∧
    r₀ = r (a₀,VFlat) ∧ 0 < r₀ ∧
    ∀ a ∈ Ico a₀ 0,
      ρstar a = r (a,0) ∧ vstar a = 2 * ρstar a ∧ rIn a = r (a,VFlat) ∧
      ∃ ε₀ > 0,
        (∀ ε ∈ Ioo 0 ε₀, a < Elem.uEps ε) ∧
        (∀ ε ∈ Ioo 0 ε₀, ∀ W : ℝ, 0 < W → W ≤ min 1 V₀ → W < T ε →
          exteriorRectangle a (Elem.uEps ε) W ⊆
            (Ico a₀ 0 ×ˢ Icc 0 V₀) ∩ exteriorRectangle a (Elem.uEps ε) (T ε) ∧
          MapsTo (V ε) (Icc 0 W) (Icc 0 V₀) ∧
          ∀ w ∈ Icc 0 W, ∃! v, v ∈ Icc 0 V₀ ∧ F ε v = w) ∧
        ∀ ε ∈ Ioo 0 ε₀, 2 * VSharp ≤ T ε ∧ VSharp < T ε ∧
          exteriorRectangle a (Elem.uEps ε) VSharp ⊆
            (Ico a₀ 0 ×ˢ Icc 0 V₀) ∩ exteriorRectangle a (Elem.uEps ε) (T ε) ∧
          MapsTo (V ε) (Icc 0 VSharp) (Icc 0 V₀) := by
  intro κ q
  have hκ : 0 < κ := by
    have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hL : 0 < |Λ| := abs_pos.mpr hΛ.ne
    dsimp [κ,kappaLN]
    positivity
  obtain ⟨UJ,VJ,CEJ,hUJ,hVJ,_,HJ⟩ :=
    P66ExtB.p66Jac_from_source_background n hn Λ hΛ C_H hCH
  obtain ⟨UC,VC,CE,hUC,hVC,hCE,HC⟩ := exterior_covering_bounds_on_source_limit n hn Λ κ C_H hΛ hκ hCH
  obtain ⟨UR,VR,C,hUR,hVR,hC,HR⟩ := P66ExtB.sourceRows_from_landed_limit n hn Λ κ C_H hΛ hκ hCH
  obtain ⟨UP,hUP,_,HP⟩ := B0ChainA.b0_source_cutoff n Λ hΛ
  let U := min UJ (min UC (min UR (min UP (1/(4 * C)))))
  let Vstar := min 1 (min VJ (min VC VR))
  have hC0 : 0 < C := zero_lt_one.trans_le hC
  refine ⟨U,Vstar,CE,lt_min hUJ (lt_min hUC (lt_min hUR (lt_min hUP (by positivity)))),
    lt_min zero_lt_one (lt_min hVJ (lt_min hVC hVR)),hCE,?_⟩
  intro a₀ V₀ ha₀ ha hV₀ Ω r φ hSol B L hΩ hr hφ κ₁ VSharp VFlat r₀ ρstar vstar rIn lo F T V
  have ha1 := ha.trans (min_le_left UJ _)
  have ha2 := ha.trans ((min_le_right UJ _).trans (min_le_left UC _))
  have ha3 := ha.trans ((min_le_right UJ _).trans ((min_le_right UC _).trans (min_le_left UR _)))
  have ha4 := ha.trans ((min_le_right UJ _).trans
    ((min_le_right UC _).trans ((min_le_right UR _).trans (min_le_left UP _))))
  have ha5 := ha.trans ((min_le_right UJ _).trans
    ((min_le_right UC _).trans ((min_le_right UR _).trans (min_le_right UP _))))
  have hV1 := hV₀.2.trans (min_le_left (1:ℝ) _)
  have hV2 := hV₀.2.trans ((min_le_right (1:ℝ) _).trans (min_le_left VJ _))
  have hV3 := hV₀.2.trans ((min_le_right (1:ℝ) _).trans
    ((min_le_right VJ _).trans (min_le_left VC _)))
  have hV4 := hV₀.2.trans ((min_le_right (1:ℝ) _).trans
    ((min_le_right VJ _).trans (min_le_right VC _)))
  let P := b0P n a₀ V₀
  have hDP : regionExt a₀ V₀ ⊆ P := fun _ h =>
    ⟨h.1,h.2.1,(b0Vchart_neg (n := n) h.2.1).le.trans h.2.2.1,h.2.2.2⟩
  have hR : IsDoubleNullSolution 3 Λ (P51x289.exterior a₀ V₀) Ω r φ :=
    Model2.isDoubleNullSolution_mono hSol.1
      (fun p hp => hDP (show p ∈ regionExt a₀ V₀ from ⟨hp.1.1,hp.1.2,hp.2⟩))
      ((uniqueDiffOn_Ico a₀ 0).prod (uniqueDiffOn_Icc hV₀.1))
  have hRows := HR a₀ V₀ ha3 ha₀ hV₀.1 hV4 B L Ω r φ hR hΩ hr hφ a₀ ⟨le_rfl,ha₀⟩
  have hκ₁ : 0 < κ₁ := by dsimp [κ₁]; positivity
  have hκ₁1 : κ₁ ≤ 1 := by
    dsimp only [κ₁]
    have hp : (4:ℝ)^(-(q+2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by dsimp [q]; nlinarith [sq_nonneg (b0c n)])
    exact (mul_le_mul (min_le_left _ _) hp (Real.rpow_nonneg (by norm_num) _) zero_le_one).trans_eq (by ring)
  have hWidth : κ₁ * V₀/2 < V₀ := by
    have hh : κ₁ * V₀ ≤ V₀ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hκ₁1 hV₀.1.le
    exact (div_le_div_of_nonneg_right hh (by norm_num)).trans_lt (half_lt_self hV₀.1)
  have hVS : VSharp = κ₁ * V₀/2 := min_eq_left hWidth.le
  have hVS₀ : 0 < VSharp := by
    rw [hVS]
    exact div_pos (mul_pos hκ₁ hV₀.1) two_pos
  have hVS₁ : VSharp ≤ min 1 V₀ :=
    le_min ((hVS.trans_le hWidth.le).trans hV1) (hVS.trans_le hWidth.le)
  have hf : VFlat ∈ Ioo 0 V₀ := by
    change 0 < VSharp/2 ∧ VSharp/2 < V₀
    refine ⟨by positivity,?_⟩
    have h := hVS.trans_lt hWidth
    linarith only [h,hVS₀]
  have hr₀ : 0 < r₀ := by
    have hSize := (hRows (a₀,VFlat) ⟨⟨le_rfl,ha₀⟩,hf.1.le,hf.2.le⟩).2.2.2.2.2.2.1
    have haAbs := abs_pos.mpr ha₀.ne
    have hquarter : |a₀| ≤ 1/4 := ha5.trans (by
      exact one_div_le_one_div_of_le (by norm_num) (by linarith))
    have hp : |a₀|^(q+1) ≤ |a₀|^(1:ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge haAbs (hquarter.trans (by norm_num))
        (by dsimp [q]; nlinarith [sq_nonneg (b0c n)])
    rw [Real.rpow_one] at hp
    have he : q+2 = 1+(q+1) := by ring
    have hsmall : C * |a₀|^(q+2) ≤ |a₀|/4 := by
      rw [he,Real.rpow_add haAbs,Real.rpow_one]
      have h := (le_div_iff₀ (show 0 < 4 * C by positivity)).mp ha5
      calc
        C * (|a₀| * |a₀|^(q+1)) = (C * |a₀|^(q+1)) * |a₀| := by ring
        _ ≤ (1/4) * |a₀| := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hp hC0.le).trans (by nlinarith only [h])) haAbs.le
        _ = |a₀|/4 := by ring
    have hlo := (abs_le.mp hSize).1
    have hn := abs_of_neg ha₀
    dsimp [r₀]
    linarith only [hlo,hsmall,hn,haAbs]
  refine ⟨hVS₀,hVS₁,hVS,rfl,hf,rfl,hr₀,?_⟩
  intro a haCone
  refine ⟨rfl,rfl,rfl,?_⟩
  let M := min 1 (eps1 a₀)
  have hM : 0 < M := by
    have habs : 0 < |a₀| := abs_pos.mpr ha₀.ne
    have hlt : |a₀| < 1 := ha5.trans_lt (by
      apply (div_lt_iff₀ (show 0 < 4 * C by positivity)).mpr
      linarith)
    dsimp [M,eps1,Real.logb]
    exact lt_min zero_lt_one (one_div_pos.mpr (div_pos
      (Real.log_pos ((one_lt_div habs).mpr hlt)) (Real.log_pos (by norm_num))))
  obtain ⟨δ,hδ,hJ⟩ := HJ a₀ V₀ M ha₀ ha1 hV₀.1 hV2 hM Ω r φ hSol B L hΩ hr hφ
  obtain ⟨θ,hθ,hθM,hSlice⟩ := exterior_source_slice n hn hΛ ha₀ hV₀.1 hM
    (P66ExtB.physicalCurveCutoff n hΛ ha₀ (HP a₀ ha4))
  obtain ⟨e,he,hCut⟩ := cutoff_uniform_threshold (abs_pos.mpr haCone.2.ne) (lt_min hδ hθ)
  have hin (ε : ℝ) (hε : ε ∈ Ioo 0 e) : ε ∈ Ioo 0 δ ∧ ε ∈ Ioo 0 θ ∧ a < uEps ε := by
    obtain ⟨hemin,_,hAbs⟩ := hCut ε hε
    refine ⟨⟨hε.1,hemin.2.trans_le (min_le_left _ _)⟩,
      ⟨hε.1,hemin.2.trans_le (min_le_right _ _)⟩,?_⟩
    rw [abs_of_neg (uEps_neg hε.1),abs_of_neg haCone.2] at hAbs
    linarith
  let e₀ := e/2
  have he₀ : 0 < e₀ := half_pos he.1
  have he₀e : e₀ < e := by dsimp [e₀]; linarith only [he.1]
  have hShrink (ε : ℝ) (hε : ε ∈ Ioc 0 e₀) : ε ∈ Ioo 0 e :=
    ⟨hε.1,hε.2.trans_lt he₀e⟩
  have hcov (ε : ℝ) (hε : ε ∈ Ioc 0 e₀) (v : ℝ) (hv : v ∈ Icc 0 V₀) :
      κ₁ ≤ derivWithin (F ε) (Icc 0 V₀) v ∧
      derivWithin (F ε) (Icc 0 V₀) v ≤ max 1 (2 * κ * CE) * (2:ℝ)^(-(q+2)) := by
    obtain ⟨heJ,heθ,_⟩ := hin ε (hShrink ε hε)
    have hJε := hJ ε heJ
    obtain ⟨hlo,hs⟩ := hSlice ε heθ
    exact HC a₀ V₀ ha2 ha₀ hV₀.1 hV3 B L Ω r φ hΩ hr hφ P hDP
      (hSol.1.2.2.2.1.differentiableOn (by norm_num)) ε ⟨hε.1,heθ.2.le.trans hθM⟩
      (lo ε) hlo.le hJε.1 hs v hv
  obtain ⟨HW,_,_,_,_,_,HSharp⟩ :=
    extRect_on_source_chart_of_inputs (CEJ := CEJ) (ε₀ := e₀) (Ω := Ω) (r := r) (κ₁ := κ₁)
      (κ₂ := max 1 (2 * κ * CE) * (2:ℝ)^(-(q+2))) (V₆ := V₀)
      (ρstar := fun u => r (u,0)) (vstar := fun u => 2 * r (u,0))
      (rIn := fun u => r (u,VFlat)) hκ hCE hV₀.1 hV1 haCone.1
      (fun ε hε => (hSlice ε (hin ε (hShrink ε ⟨hε.1,hε.2.le⟩)).2.1).1.le)
      (fun ε hε => by
        obtain ⟨heJ,_,hae⟩ := hin ε (hShrink ε ⟨hε.1,hε.2.le⟩)
        have H := hJ ε heJ
        refine ⟨⟨hae.le,uEps_neg hε.1⟩,hε.2,?_⟩
        simpa only [max_assoc,q,κ] using H.2.2)
      ⟨rfl,rfl,rfl,hVS,rfl,hf,rfl,hr₀,fun _ _ => ⟨rfl,rfl,rfl⟩⟩
      ⟨rfl,hcov⟩
  exact ⟨e₀,he₀,fun ε hε => (hin ε (hShrink ε ⟨hε.1,hε.2.le⟩)).2.2,HW,HSharp⟩

end CriticalCollapse.Remainder
