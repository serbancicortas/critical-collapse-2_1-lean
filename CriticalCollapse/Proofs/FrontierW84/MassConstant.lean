module

public import CriticalCollapse.Proofs.FrontierW83.GammaAsymptotics
public import CriticalCollapse.Proofs.FrontierW83.AppData
public import CriticalCollapse.Proofs.FrontierBP.Background
public import CriticalCollapse.Proofs.NonColl.LandedBackgroundJetCompatibility
public import CriticalCollapse.Proofs.B0ChainA.Ninth.Complete
public import CriticalCollapse.Proofs.B0ChainA.Ninth.ExteriorComplete
public import CriticalCollapse.Proofs.FrontierMG.Gamma
public import CriticalCollapse.Proofs.FrontierMG.GammaUniversal
public import CriticalCollapse.Proofs.MgEndA.RadiusError
public import CriticalCollapse.Proofs.Mga268.ConeRadius
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section
set_option autoImplicit false
namespace CriticalCollapse.FrontierW84

open Set Filter Topology B0 B0x287 CextO DoubleNull Elem P51x289
open scoped ContDiff

/-- Transport the B0-IN51 auxiliary data across representatives of the same
closed Region II background, keeping the auxiliary fields fixed. -/
private def transportRadiusAuxiliaryFamily {n : ℕ} {Λ κ C H uIn V₀ : ℝ}
    {B : ExteriorBackground 3 n Λ κ C uIn} {B₀ : ExteriorBackground 3 n Λ κ H uIn}
    (hD : B.domain = B₀.domain)
    (hΩ : EqOn B.lapse B₀.lapse B₀.domain)
    (hr : EqOn B.radius B₀.radius B₀.domain)
    (hφ : EqOn B.scalar B₀.scalar B₀.domain)
    (F : ExteriorAuxiliaryFamily B V₀) : ExteriorAuxiliaryFamily B₀ V₀ where
  lapse := F.lapse
  radius := F.radius
  scalar := F.scalar
  solution := F.solution
  radius_pos := F.radius_pos
  incoming := by
    intro ε hε hεU u hu
    have hp := B₀.cone u ⟨hu.1,hu.2.trans_lt (neg_neg_of_pos hε)⟩
    obtain ⟨hl,hR,hP⟩ := F.incoming ε hε hεU u hu
    exact ⟨hl.trans (hΩ hp),hR.trans (hr hp),hP.trans (hφ hp)⟩
  outgoing_scalar := by
    intro ε hε hεU V hV
    rw [F.outgoing_scalar ε hε hεU V hV,hD]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Calc.iterate_partialV_congr j hφ (B₀.cone _ ⟨by linarith,by linarith⟩)]
  outgoing_lapse := by
    intro ε hε hεU V hV
    rw [F.outgoing_lapse ε hε hεU V hV,hD]
    apply Finset.sum_congr rfl
    intro j hj
    have he : EqOn (fun p => Real.log (B.lapse p))
        (fun p => Real.log (B₀.lapse p)) B₀.domain :=
      fun p hp => congrArg Real.log (hΩ hp)
    rw [Calc.iterate_partialV_congr j he (B₀.cone _ ⟨by linarith,by linarith⟩)]
  outgoing_radius := F.outgoing_radius
  radius_initial_jet := by
    intro ε hε hεU
    rw [F.radius_initial_jet ε hε hεU,hD,
      DoubleNull.partialV_congr hr (B₀.cone _ ⟨by linarith,by linarith⟩)]

/-- Graph node MG-APP-MASS#constant-estimate (MASS-GAP L850):
the B0-IN51 exterior radius estimate for the actual limit fields. The
estimate uses the canonical Region II trace coefficient internally, so its
constant is uniform over representatives of the standing background. -/
private theorem exteriorRadiusEstimate (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar C : ℝ, 0 < U ∧ 0 < Vstar ∧ 1 ≤ C ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 Vstar,
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ω r φ →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n Ω)
        (fun p => r (toUV n p)) (fun p => φ (toUV n p)) →
    let κ := kappaLN n (b0c n) Λ
    ∀ C_H : ℝ, ∀ B : ExteriorBackground 3 n Λ κ C_H uIn,
      B.domain = toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn →
      EqOn B.lapse Ω B.domain → EqOn B.radius r B.domain → EqOn B.scalar φ B.domain →
    ∀ F : ExteriorAuxiliaryFamily B V₀,
      localCkLimit 3 uIn V₀ F.lapse Ω →
      localCkLimit 4 uIn V₀ F.radius r →
      localCkLimit 3 uIn V₀ F.scalar φ →
    ∀ p ∈ exterior uIn V₀, |r p + p.1 / 2| ≤ C * |p.1| ^ (b0c n ^ 2 + 2) := by
  let κ := kappaLN n (b0c n) Λ
  have hκ : 0 < κ := by
    dsimp [κ]
    unfold kappaLN
    have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hΛR : 0 < |Λ| := abs_pos.mpr hΛ.ne
    positivity
  obtain ⟨UN,hUN,H,hH,Hbg⟩ := FrontierMG.gtContN52_backgroundK3 n hn Λ hΛ
  obtain ⟨AU,hAU,UU,hUU,CU,hCU,Hunique⟩ := RiiOwnerB.bootstrapClosureII n hn Λ hΛ
  obtain ⟨UE,VE,CE,hUE,hVE,hCE,Hext⟩ :=
    ExtOwnerD.p51e3Lambda0_closed n hn Λ κ H hΛ hκ hH
  obtain ⟨UP,hUP,_,hCut⟩ := B0ChainA.b0_source_cutoff n Λ hΛ
  let U := min (min UN UU) (min UE UP)
  refine ⟨U,VE,CE,lt_min (lt_min hUN hUU) (lt_min hUE hUP),hVE,hCE,?_⟩
  intro uIn hu V₀ hV Ω r φ hsol hcP κ' CH B hBD hBO hBR hBF F hOL hRL hFL
  have huU : |uIn| ≤ U := by rw [abs_of_neg hu.2]; linarith [hu.1]
  have hUNcut : U ≤ UN := (min_le_left _ _).trans (min_le_left _ _)
  have hUUcut : U ≤ UU := (min_le_left _ _).trans (min_le_right _ _)
  have hUEcut : U ≤ UE := (min_le_right _ _).trans (min_le_left _ _)
  have hUPcut : U ≤ UP := (min_le_right _ _).trans (min_le_right _ _)
  have huN : uIn ∈ Ico (-UN) 0 := ⟨(neg_le_neg hUNcut).trans hu.1, hu.2⟩
  have huUniq : uIn ∈ Ico (-UU) 0 := ⟨(neg_le_neg hUUcut).trans hu.1, hu.2⟩
  have huE : |uIn| ≤ UE := huU.trans hUEcut
  have hP₁ := hCut uIn (huU.trans hUPcut)
  have hVE₀ := hV.2
  obtain ⟨B₀,hB₀D,_hm,_hf,Ωp,rp,φp,hsp,hcp,hChart⟩ := Hbg uIn huN
  obtain ⟨hpaper,_⟩ := B0ChainB.paperChart_solutionAndPartialV hn hu.2 hV.1 hsol
  let RP := fun p => r (toUV n p)
  let ΦP := fun p => φ (toUV n p)
  have hsP : IsDoubleNullSolution 2 Λ (b0D uIn) (paperLapse n Ω) RP ΦP :=
    ⟨le_rfl,hpaper.2.1,hpaper.2.2.1.of_le (by norm_num),
      hpaper.2.2.2.1.of_le (by norm_num),hpaper.2.2.2.2.1.of_le (by norm_num),
      hpaper.2.2.2.2.2⟩
  obtain ⟨_,Ωc,rc,φc,_,_,_,_,_,_,_,hIdent,_⟩ :=
    Hunique (b0c n) (b0c_sq_eq n hn) uIn huUniq
  obtain ⟨eOp,erp,eφp⟩ := hIdent Ωp rp φp hsp hcp
  obtain ⟨eO,eR,eF⟩ := hIdent (paperLapse n Ω) RP ΦP hsP hcP
  let P := toUV n '' B0.regionII n Λ uIn
  have hEq : ∀ p ∈ P, B.lapse p = B₀.lapse p ∧ B.radius p = B₀.radius p ∧ B.scalar p = B₀.scalar p := by
    rintro _ ⟨p,hp,rfl⟩
    have hpD : p ∈ b0D uIn := by
      rw [← regionI_union_regionII hΛ (B0ChainA.glue_curve_gap hΛ hu.2 hP₁)]
      exact Or.inr hp
    have hpB : toUV n p ∈ B.domain := by rw [hBD]; exact Or.inl (mem_image_of_mem _ hp)
    obtain ⟨hO₀,hR₀,hF₀⟩ := hChart p hp
    have hJ : (2*(n:ℝ)*|b0Vchart n p.2|^(2*(n:ℝ)-1)) ≠ 0 :=
      (CovRootA.centreChartJacobian hn hpD.2.2).1.ne'
    refine ⟨?_,?_,?_⟩
    · rw [hBO hpB,hO₀,← eOp hpD,eO hpD]
      unfold paperLapse
      exact (mul_div_cancel₀ _ hJ).symm
    · exact (hBR hpB).trans ((eR hpD).symm.trans ((erp hpD).trans hR₀.symm))
    · exact (hBF hpB).trans ((eF hpD).symm.trans ((eφp hpD).trans hF₀.symm))
  have transfer {f g : ℝ × ℝ → ℝ}
      (hf : ContinuousOn f B.domain) (hg : ContinuousOn g B₀.domain) (he : EqOn f g P) :
      EqOn f g B₀.domain := by
    rw [hBD] at hf
    rw [hB₀D] at hg ⊢
    exact B0ChainA.reg41_extension_unique (by omega : 1 ≤ n) hΛ hf hg he
  let Fn : ExteriorAuxiliaryFamily B₀ V₀ := transportRadiusAuxiliaryFamily (hBD.trans hB₀D.symm)
    (transfer B.solution.2.2.1.continuousOn B₀.solution.2.2.1.continuousOn
      (fun p hp => (hEq p hp).1))
    (transfer B.solution.2.2.2.1.continuousOn B₀.solution.2.2.2.1.continuousOn
      (fun p hp => (hEq p hp).2.1))
    (transfer B.solution.2.2.2.2.1.continuousOn B₀.solution.2.2.2.2.1.continuousOn
      (fun p hp => (hEq p hp).2.2)) F
  have hsub : exterior uIn V₀ ⊆ b0P n uIn V₀ :=
    fun p hp => ⟨hp.1.1,hp.1.2,(b0Vchart_neg hp.1.2).le.trans hp.2.1,hp.2.2⟩
  have hsE := Model2.isDoubleNullSolution_mono hsol hsub
    ((uniqueDiffOn_Ico uIn 0).prod (uniqueDiffOn_Icc hV.1))
  have hE := (Hext uIn V₀ huE hu.2 hV.1 hVE₀ B₀ Fn Ω r φ hsE hOL hRL hFL).1
  intro p hp
  have hRadius := (hE p hp).2.2.2.2.1
  rwa [show b0c n ^ 2 + 1 + 1 = b0c n ^ 2 + 2 by ring] at hRadius


/-- Graph node MG-APP-MASS#constant-estimate (MASS-GAP L851):
the two powers of the initial label reduce to explicit powers of 2 and 4. -/
private theorem endpointPowers {ε : ℝ} (hε : 0 < ε) :
    |uEps ε| ^ (4 * ε) = 1/16 ∧ |uEps ε| ^ (-2 * ε^2) = (4:ℝ)^ε := by
  constructor
  · rw [bn01_abs_rpow, show -(4 * ε / ε) = -4 by field_simp [hε.ne']]
    norm_num
  · rw [bn01_abs_rpow, show -(-2 * ε^2 / ε) = 2 * ε by field_simp [hε.ne'],
      Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ)), Real.rpow_two]
    norm_num

/-- Graph node MG-APP-MASS#constant-estimate (MASS-GAP L851–853):
one coefficient and cutoff control the relative epsilon factor for every
endpoint error of size at most one percent. -/
private theorem uniformFactor {A : ℝ} (hA : 0 < A) :
    ∃ e L : ℝ, 0 < e ∧ 0 < L ∧ L*e ≤ 29/100 ∧
      ∀ ε ∈ Ioo 0 e, ∀ η : ℝ, |η| ≤ 1/100 →
        |16*((2:ℝ)^(ε*(2-ε))*(A*|uEps ε|^(-2:ℝ)*(1+η))^(-ε*(2-ε)))-1| ≤
          L * ε := by
  let M := 4 * Real.log 2 + 2 * |Real.log A| + 2
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hM : 0 < M := by dsimp [M]; positivity
  let e := min 1 ((29/100) / (2*M))
  have he : 0 < e := lt_min zero_lt_one (div_pos (by norm_num) (by positivity))
  have heM : (2*M)*e ≤ 29/100 := by
    have h := (le_div_iff₀ (show 0 < 2*M by positivity)).mp (min_le_right 1 ((29/100)/(2*M)))
    simpa only [mul_comm] using h
  refine ⟨e,2*M,he,by positivity,heM,?_⟩
  intro ε hε η hη
  have hε₁ := hε.2.le.trans (min_le_left _ _ : e ≤ 1)
  have hε₀ := hε.1
  have hη' := abs_le.mp hη
  have hepos : 0 < 1+η := by linarith only [hη'.1]
  have hlogη : |Real.log (1+η)| ≤ 1 := by
    rw [abs_le]
    have hlow := Real.log_le_sub_one_of_pos (inv_pos.mpr hepos)
    rw [Real.log_inv] at hlow
    have hinv : (1+η)⁻¹ ≤ 2 := by
      rw [← one_div]
      exact (div_le_iff₀ hepos).2 (by linarith only [hη'.1])
    have hhigh := Real.log_le_sub_one_of_pos hepos
    constructor <;> linarith
  let B := (4-ε)*Real.log 2 - (2-ε)*Real.log A - (2-ε)*Real.log (1+η)
  have hB : |B| ≤ M := by
    calc
      |B| ≤ |(4-ε)*Real.log 2| + |(2-ε)*Real.log A| + |(2-ε)*Real.log (1+η)| :=
        (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ M := by
        dsimp [M]
        simp only [abs_mul,abs_of_nonneg (by linarith : 0 ≤ 4-ε),
          abs_of_nonneg (by linarith : 0 ≤ 2-ε),abs_of_nonneg hlog2]
        have hfirst := mul_le_mul_of_nonneg_right
          (show 4-ε ≤ 4 by linarith) hlog2
        have hsecond := mul_le_mul_of_nonneg_right
          (show 2-ε ≤ 2 by linarith) (abs_nonneg (Real.log A))
        have hthird : (2-ε)*|Real.log (1+η)| ≤ 2 := by
          calc
            _ ≤ 2 * 1 := mul_le_mul (by linarith) hlogη (abs_nonneg _) (by norm_num)
            _ = _ := by norm_num
        exact add_le_add (add_le_add hfirst hsecond) hthird
  have hExpArg : |ε * B| ≤ ε * M := by
    rw [abs_mul,abs_of_pos hε₀]
    exact mul_le_mul_of_nonneg_left hB hε₀.le
  have hArg : |ε * B| ≤ 1 := by
    have hmε := mul_le_mul_of_nonneg_left hε.2.le (show 0 ≤ 2*M by positivity)
    nlinarith only [hExpArg,hmε,heM]
  have hExp :
      16*((2:ℝ)^(ε*(2-ε))*(A*|uEps ε|^(-2:ℝ)*(1+η))^(-ε*(2-ε))) =
        Real.exp (ε * B) := by
    have hu : 0 < |uEps ε| := by rw [abs_uEps]; positivity
    rw [Real.mul_rpow (by positivity : 0 ≤ A*|uEps ε|^(-2:ℝ)) hepos.le,
      Real.mul_rpow hA.le (Real.rpow_nonneg hu.le _), ← Real.rpow_mul hu.le, bn01_abs_rpow]
    have hpow : -((-2:ℝ)*(-ε*(2-ε))/ε) = -4+2*ε := by
      field_simp [hε₀.ne']
      ring
    rw [hpow,show (-4+2*ε:ℝ) = -4 + (2*ε) by ring,
      Real.rpow_add (by norm_num : (0:ℝ)<2)]
    norm_num
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
      Real.rpow_def_of_pos hA, Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
      Real.rpow_def_of_pos hepos]
    dsimp only [B]
    rw [show ε*((4-ε)*Real.log 2-(2-ε)*Real.log A-(2-ε)*Real.log (1+η)) =
      Real.log 2*(ε*(2-ε)) + Real.log A*(-ε*(2-ε)) +
        Real.log 2*(2*ε) + Real.log (1+η)*(-ε*(2-ε)) by ring]
    simp only [Real.exp_add]
    ring
  rw [hExp]
  calc
    _ ≤ 2 * |ε * B| := Real.abs_exp_sub_one_le hArg
    _ ≤ 2 * (ε * M) := mul_le_mul_of_nonneg_left hExpArg (by norm_num)
    _ = _ := by ring

/-- Graph node MG-APP-MASS#constant-estimate (MASS-GAP L849–853):
the endpoint radius and gamma expansions give the exact power splitting
and the quarter bound. The cutoff and the three error coefficients are
fixed by n and Lambda before the prescribed B0 background and endpoint. -/
theorem mgAppMass_constantEstimate (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U Vstar ε₁ C_R C_η L : ℝ,
      0 < U ∧ 0 < Vstar ∧ 0 < ε₁ ∧ 0 < C_R ∧ 0 < C_η ∧ 0 < L ∧
    Tendsto (fun ε : ℝ => (2:ℝ)^(ε*(2-ε))) (𝓝[>] 0) (𝓝 1) ∧
    Tendsto (fun ε : ℝ => (4:ℝ)^ε) (𝓝[>] 0) (𝓝 1) ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 Vstar,
    ∀ Ω r φ : ℝ × ℝ → ℝ,
      FrontierBP.IsB0Solution n Λ uIn V₀ Ω r φ →
    let κ := kappaLN n (b0c n) Λ
    (∀ p ∈ regionExt uIn V₀,
      κ / 4 * |p.1| ^ (b0c n ^ 2 + 2) ≤ partialV (regionExt uIn V₀) r p ∧
      0 < κ / 4 * |p.1| ^ (b0c n ^ 2 + 2)) →
    ∀ C_H : ℝ, ∀ B : ExteriorBackground 3 n Λ κ C_H uIn,
      B.domain = toUV n '' B0.regionII n Λ uIn ∪ coneC0minus uIn →
      EqOn B.lapse Ω B.domain → EqOn B.radius r B.domain → EqOn B.scalar φ B.domain →
    ∀ F : ExteriorAuxiliaryFamily B V₀,
      localCkLimit 3 uIn V₀ F.lapse Ω →
      localCkLimit 4 uIn V₀ F.radius r →
      localCkLimit 3 uIn V₀ F.scalar φ →
    ∀ ε ∈ Ioo 0 ε₁, uEps ε ∈ Ico uIn 0 →
    let R := forwardRadius r V₀ ε
    let g := MgEndA.physicalGamma (b0P n uIn V₀) Ω r (uEps ε,V₀)
    let A := 4*(b0c n^2+2)/|Λ|
    let γd := dataGamma R (forwardDatum n r φ V₀ ε) R
    let f := (2:ℝ)^(ε*(2-ε))*g^(-ε*(2-ε))
    ∃ ηR η₁ : ℝ,
      R = |uEps ε|/2 * (1+ηR) ∧
      |ηR| ≤ C_R * |uEps ε|^(b0c n^2+1) ∧
      g = A * |uEps ε|^(-2:ℝ) * (1+η₁) ∧ |η₁| ≤ C_η * |uEps ε|^(2-b0alpha n) ∧
      |Λ| * R^2 * g = (b0c n^2+2)*(1+ηR)^2*(1+η₁) ∧
      |Λ| * R^2 * g ≤ 31/10 ∧
      g^(-ε*(2-ε)) = |uEps ε|^(4*ε) * |uEps ε|^(-2*ε^2) *
        A^(-ε*(2-ε)) * (1+η₁)^(-ε*(2-ε)) ∧
      |uEps ε|^(4*ε) = 1/16 ∧ |uEps ε|^(-2*ε^2) = (4:ℝ)^ε ∧
      |16*f-1| ≤ L*ε ∧
      |Λ| * R^2 * γd = (|Λ| * R^2 * g)*f ∧
      |Λ| * R^2 * γd ≤ (31/160)*(1+L*ε) ∧
      (31/160)*(1+L*ε) ≤ 1/4 := by
  obtain ⟨UR,VR,CR,hUR,hVR,hCR,estimateR⟩ := exteriorRadiusEstimate n hn Λ hΛ
  obtain ⟨UG,VG,CG,hUG,hVG,hCG,eG,heG,estimateG⟩ :=
    FrontierW83.mgAppMass_gammaAsymptotics n hn Λ hΛ
  let A := 4*(b0c n^2+2)/|Λ|
  have hA : 0 < A := div_pos (by positivity) (abs_pos.mpr hΛ.ne)
  obtain ⟨eF,L,heF,hL,hLeF,factor⟩ := uniformFactor hA
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    (continuous_id.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hExp : Tendsto (fun ε : ℝ => ε*(2-ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using ht.mul (tendsto_const_nhds.sub ht)
  have htwo : Tendsto (fun ε : ℝ => (2:ℝ)^(ε*(2-ε))) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (2:ℝ)) (𝓝[>] 0) (𝓝 2)).rpow
        hExp (Or.inl (by norm_num))
  have hfour : Tendsto (fun ε : ℝ => (4:ℝ)^ε) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.rpow_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℝ => (4:ℝ)) (𝓝[>] 0) (𝓝 4)).rpow
        ht (Or.inl (by norm_num))
  have hu : Tendsto (fun ε : ℝ => |uEps ε|) (𝓝[>] 0) (𝓝 0) := by
    simpa only [abs_zero] using (bn01_tendsto_zero.mono_right nhdsWithin_le_nhds).abs
  have hExpR : 0 < b0c n^2+1 := by positivity
  have hRadiusSmall : Tendsto (fun ε => (2*CR) * |uEps ε|^(b0c n^2+1))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hExpR.ne',mul_zero] using
      (hu.rpow_const (Or.inr hExpR.le)).const_mul (2*CR)
  obtain ⟨eR,heR,smallR⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hRadiusSmall.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/100)))
  refine ⟨min UR UG,min VR VG,min eF (min eR eG),2*CR,CG,L,lt_min hUR hUG,lt_min hVR hVG,
    lt_min heF (lt_min heR heG),by linarith,hCG,hL,htwo,hfour,?_⟩
  intro uIn huIn V₀ hV Ω r φ hBg κ hExt CH B hBD hBO hBR hBF F hOL hRL hFL ε hε hεu R g A' γd f
  have hCenter :=
    (NonColl.nonCollapsingDataDefinition_smoothPaperBackground hn hΛ huIn.2 hV.1 hBg).2
  have hR := estimateR uIn ⟨(neg_le_neg (min_le_left UR UG)).trans huIn.1,huIn.2⟩
    V₀ ⟨hV.1,hV.2.trans (min_le_left _ _)⟩ Ω r φ hBg.1 hCenter CH B hBD hBO hBR hBF F hOL hRL hFL
    (uEps ε,V₀) ⟨hεu,hV.1.le,le_rfl⟩
  obtain ⟨hRad,hRadErr⟩ := MgEndA.mgAppMass_radiusRelative (c := b0c n) hεu.2 hR
  have hG := estimateG uIn ⟨(neg_le_neg (min_le_right UR UG)).trans huIn.1,huIn.2⟩
    V₀ ⟨hV.1,hV.2.trans (min_le_right _ _)⟩ Ω r φ hBg hCenter hExt CH B hBD hBO hBR hBF F hOL hRL hFL
  have heF' : ε ∈ Ioo 0 eF := ⟨hε.1,hε.2.trans_le (min_le_left _ _)⟩
  have heR' : ε ∈ Ioo 0 eR := ⟨hε.1,hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have heG' : ε ∈ Ioo 0 eG := ⟨hε.1,hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨η₁,hγ,hη,hηSmall⟩ := hG.2.2.2 ε heG' hεu
  have hScale : γd = (2:ℝ)^(ε*(2-ε))*g^((1-ε)^2) :=
    hG.1 ε hε.1 hεu V₀ ⟨(Mga268.mgApp_cone_endpoints hε.1 hV.1).le,le_rfl⟩
  let ηR := MgEndA.radiusError r V₀ ε
  have hRad' : R = |uEps ε|/2 * (1+ηR) := hRad
  have hRadErr' : |ηR| ≤ (2*CR) * |uEps ε|^(b0c n^2+1) := hRadErr
  have hηpos : 0 < 1+η₁ := by linarith only [(abs_le.mp hηSmall).1]
  have hg : 0 < g := by
    change 0 < MgEndA.physicalGamma (b0P n uIn V₀) Ω r (uEps ε,V₀)
    rw [hγ]
    have hU : 0 < |uEps ε| := abs_pos.mpr hεu.2.ne
    exact mul_pos (mul_pos hA (Real.rpow_pos_of_pos hU _)) hηpos
  have hγ' : g = A * |uEps ε|^(-2:ℝ)*(1+η₁) := hγ
  obtain ⟨hProduct,hThree⟩ := Mgapp295.mgAppMass_background_product hΛ
    (b0Par_c_sq_mem n hn).1.2 (abs_pos.mpr hεu.2.ne) hRad' hγ'
    (hRadErr'.trans (smallR heR').le) hηSmall
  have hFactor : |16*f-1| ≤ L*ε := by
    simpa only [f,hγ'] using factor ε heF' η₁ hηSmall
  have hMass : |Λ| * R^2 * γd = (|Λ| * R^2 * g)*f := by
    rw [hScale,show (1-ε)^2 = 1+(-ε*(2-ε)) by ring,Real.rpow_add hg,Real.rpow_one]
    dsimp only [f]
    ring
  obtain ⟨hPow1,hPow2⟩ := endpointPowers hε.1
  refine ⟨ηR,η₁,hRad',hRadErr',hγ,hη,hProduct,hThree,
    Mgapp295.mgAppMass_gamma_power_decomposition hA hηpos hγ',hPow1,hPow2,hFactor,hMass,?_,?_⟩
  · rw [hMass]
    have hUpper : f ≤ (1+L*ε)/16 := by linarith only [(abs_le.mp hFactor).2]
    calc
      _ ≤ (31/10)*((1+L*ε)/16) :=
        mul_le_mul hThree hUpper (by dsimp [f]; positivity) (by norm_num)
      _ = _ := by ring
  · have heL := mul_le_mul_of_nonneg_left heF'.2.le hL.le
    linarith only [heL,hLeF]

/-- Graph node MG-APP-MASS#constant-estimate (MASS-GAP L840–865), literal
uniform-range obstruction: a positive cutoff uniform in the initial label
cannot by itself place every endpoint on its prescribed background. -/
theorem mgAppMass_literal_uniform_endpoint_obstruction (U : ℝ) (hU : 0 < U) :
    ¬ ∃ ε₁ > 0, ∀ uIn ∈ Ico (-U) (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) ε₁,
      uEps ε ∈ Ico uIn 0 := by
  rintro ⟨ε₁,hε₁,hcap⟩
  exact FrontierW83.mgAppData_uniformConeCap_impossible U hU
    ⟨ε₁,hε₁,fun uIn hu ε he => (hcap uIn ⟨hu.1.le,hu.2⟩ ε he).1⟩

end CriticalCollapse.FrontierW84
