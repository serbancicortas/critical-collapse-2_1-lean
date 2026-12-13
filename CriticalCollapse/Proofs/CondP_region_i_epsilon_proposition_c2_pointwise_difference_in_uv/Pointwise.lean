module

public import CriticalCollapse.Proofs.Skel.P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv
public import CriticalCollapse.Proofs.FrontierRR.RegionIDifferences
public import CriticalCollapse.Proofs.RiEps.OmittedOnSource
public import CriticalCollapse.Proofs.RiEps.PrescribedBackgroundRestriction
public import CriticalCollapse.Proofs.RiEps.EpsilonOrder
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_c2_pointwise_difference_in_uv.Radius
public import CriticalCollapse.Proofs.CondP_region_i_epsilon_proposition_c2_pointwise_difference_in_uv.Incoming

@[expose] public section
namespace CriticalCollapse.Cond

open Set DoubleNull NCData Elem GammaCe Ri211 RiEps B0 B0x287
open scoped Function

set_option autoImplicit false

/-- Identify the difference fields of the prescribed solution with those of
a construction that uses a wider background strip. -/
private theorem prescribedDifferences_eq
    {uIn t c Λ ε K K' : ℝ} (hΛ : Λ < 0) (hK : 0 < K) (hK' : 0 < K')
    (ht : t < 0) (hIn : uIn ≤ t)
    (S T : NonCollapsingSolutionData t (vCurveEps c Λ ε t) ε Λ)
    (hSB : S.domain = regionK (c^2) K uIn) (hTB : T.domain = regionK (c^2) K' uIn) :
    let D := regionIEps uIn t c Λ ε
    S.domainEps = D → T.domainEps = D →
    D ⊆ S.domain → D ⊆ T.domain →
    HasCenterData S.domain (phiCenterLog c) S.OmegaSq S.radius S.phi →
    HasCenterData T.domain (phiCenterLog c) T.OmegaSq T.radius T.phi →
    HasCenterData S.domainEps (phiCenterLog (cEps c ε)) S.OmegaEpsSq S.radiusEps S.phiEps →
    HasCenterData T.domainEps (phiCenterLog (cEps c ε)) T.OmegaEpsSq T.radiusEps T.phiEps →
    EqOn S.radius T.radius D ∧
    EqOn (scalarDifference S.phi S.phiEps ε) (scalarDifference T.phi T.phiEps ε) D ∧
    EqOn (radiusDifference S.radius S.radiusEps) (radiusDifference T.radius T.radiusEps) D := by
  intro D hSE hTE hsubS hsubT hdSB hdTB hdSE hdTE
  have hE := prescribedRegionI_eq_of_backgroundRestriction hΛ hK hK' ht hIn S.hab S T
    hSB hTB hSE hTE hdSB hdTB hdSE hdTE
  have hB (p : ℝ × ℝ) (hp : p ∈ D) : S.radius p = T.radius p ∧ S.phi p = T.phi p := by
    have hpS := hsubS hp
    have hpT := hsubT hp
    rcases hp.2.2.1.lt_or_eq with hOff | hAxis
    · obtain ⟨hφ, hr⟩ := backgroundRegionI_jets_eq_on_overlap hΛ hK hK'
        (hSB ▸ S.solution) (hTB ▸ T.solution) (hSB ▸ hdSB) (hTB ▸ hdTB)
        p (hSB ▸ hpS) (hTB ▸ hpT) hOff
      have h0 : (0 : ℕ) ≤ 3 := by decide
      have h1 : (0 : ℕ) ≤ 4 := by decide
      exact ⟨by simpa using congrArg (fun L => L (fun _ => 0)) (hr 0 h1),
        by simpa using congrArg (fun L => L (fun _ => 0)) (hφ 0 h0).2⟩
    · exact ⟨((hdSB.1 p hpS).2.mpr hAxis).trans ((hdTB.1 p hpT).2.mpr hAxis).symm,
        (hdSB.2 p hpS hAxis).2.1.trans (hdTB.2 p hpT hAxis).2.1.symm⟩
  exact ⟨fun p hp => (hB p hp).1,
    fun p hp => by simp [scalarDifference, (hB p hp).2, (hE p hp).2.2],
    fun p hp => by simp [radiusDifference, (hB p hp).1, (hE p hp).2.1]⟩

private theorem splitWeight {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (a b l : ℝ) :
    u^a*v^b*(u/v)^l = u^(a+l)*v^(b-l) := by
  rw [Real.div_rpow hu.le hv.le, Real.rpow_add hu, sub_eq_add_neg, Real.rpow_add hv,
    Real.rpow_neg hv.le, div_eq_mul_inv]
  ring

private theorem ratioWeight {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (a b : ℝ) :
    u^a*v^(-a-b) = (u/v)^a*v^(-b) := by
  rw [Real.div_rpow hu.le hv.le, show -a-b = -a + -b by ring, Real.rpow_add hv,
    Real.rpow_neg hv.le, div_eq_mul_inv]
  ring

private theorem scalarValueWeight {f r u v Z₀ Z Cv A C ε e₁ loss : ℝ}
    (hr : 0 ≤ r) (hu : 0 < u) (hv : 0 < v) (hZ₀ : 0 ≤ Z₀) (hZ : Z₀ ≤ Z)
    (hCv : Cv ≤ C) (hA : A ≤ C) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hEnergy : f ≤ Cv*ε*r*u^(e₁-loss))
    (hValue : f ≤ A*ε*min (r^3*Z₀) (r^2*Z₀*v)) :
    f ≤ C*ε*min (r*u^(e₁-loss)) (min (r^3*Z) (r^2*Z*v)) := by
  rw [mul_min_of_nonneg _ _ (mul_nonneg hC hε),
    mul_min_of_nonneg _ _ (mul_nonneg hC hε)]
  refine le_min (hEnergy.trans ?_) (le_min (hValue.trans ?_) (hValue.trans ?_))
  · rw [mul_assoc (Cv*ε)]
    gcongr
  · gcongr
    exact (min_le_left _ _).trans (by gcongr)
  · gcongr
    exact (min_le_right _ _).trans (by gcongr)

private theorem scalarFirstWeights {fu fv r u v X Z₀ Z Cr A C ε k e₁ θ loss : ℝ}
    (hr : 0 ≤ r) (hu : 0 < u) (hv : 0 < v) (hX : 1 ≤ X) (hXEq : u/v = X)
    (hZ₀ : 0 ≤ Z₀) (hZ : Z₀ ≤ Z) (hCr : Cr ≤ C) (hA : A ≤ C)
    (hCr4 : 4*Cr ≤ C) (hC : 0 ≤ C) (hε : 0 ≤ ε) (hLoss : loss = 4*θ)
    (hθLoss : θ ≤ loss)
    (hFuA : fu ≤ Cr*ε*u^(e₁-4*θ))
    (hFuZ : fu ≤ A*ε*(r^2*Z₀))
    (hFuV : fu ≤ (4*Cr)*ε*(r*Z*v))
    (hFvZ : fv ≤ A*ε*(r^2*Z₀))
    (hFvA : fv ≤ Cr*ε*(u^(k+1)*v^(-k)*X^θ+u^(e₁-4*θ))) :
    fu ≤ C*ε*min (u^(e₁-loss)) (min (r^2*Z) (r*Z*v)) ∧
    fv ≤ C*ε*r^2*Z ∧
    fv ≤ C*ε*(u*X^(k+loss)+u^(e₁-loss)) := by
  have hZpos := hZ₀.trans hZ
  have hX0 := zero_lt_one.trans_le hX
  have hPower : u^(k+1)*v^(-k) = u*X^k := by
    rw [← hXEq, Real.rpow_add hu, Real.rpow_one,
      Real.div_rpow hu.le hv.le, Real.rpow_neg hv.le, div_eq_mul_inv]
    ring
  have hWeighted : A*ε*(r^2*Z₀) ≤ C*ε*(r^2*Z) := by gcongr
  refine ⟨?_, ?_, hFvA.trans ?_⟩
  · rw [mul_min_of_nonneg _ _ (mul_nonneg hC hε),
      mul_min_of_nonneg _ _ (mul_nonneg hC hε)]
    refine le_min (hFuA.trans ?_) (le_min (hFuZ.trans hWeighted) (hFuV.trans ?_))
    · rw [hLoss]
      gcongr
    · gcongr
  · rw [mul_assoc (C*ε)]
    exact hFvZ.trans hWeighted
  · rw [hPower, mul_assoc u, ← Real.rpow_add hX0, ← hLoss]
    gcongr

private theorem scalarSecondWeights {fvv fuu fuvv r u v X Cr A B C ε k θ loss : ℝ}
    (hr : 0 ≤ r) (hu : 0 < u) (hv : 0 < v) (hX : 1 ≤ X) (hXEq : u/v = X)
    (hCr : Cr ≤ C) (hA : A ≤ C) (hB : B ≤ C) (hC : 0 ≤ C) (hε : 0 ≤ ε)
    (hLoss : loss = 4*θ) (hθLoss : θ ≤ loss)
    (hFvv : fvv ≤ Cr*ε*r*u^k*v^(-k-1)*X^(4*θ))
    (hFuu : fuu ≤ A*ε/u^2*X^((1/2 : ℝ)+θ))
    (hFuvv : fuvv ≤ B*ε*u^(k+θ)*v^(-k-1-θ)) :
    fvv ≤ C*ε*r*X^(k+loss)/v ∧
    fuu ≤ C*ε*u^(-2 : ℝ)*X^((1/2 : ℝ)+loss) ∧
    fuvv ≤ C*ε*X^(k+loss)/v := by
  have hX0 := zero_lt_one.trans_le hX
  have hPower (a : ℝ) : u^a*v^(-a-1) = X^a/v := by
    rw [ratioWeight hu hv a 1, hXEq, Real.rpow_neg hv.le, Real.rpow_one, div_eq_mul_inv]
  refine ⟨hFvv.trans ?_, hFuu.trans ?_, hFuvv.trans ?_⟩
  · rw [mul_assoc (Cr*ε*r), hPower k]
    calc
      _ = Cr*ε*r*(X^k*X^(4*θ))/v := by ring
      _ = Cr*ε*r*X^(k+loss)/v := by rw [← Real.rpow_add hX0, hLoss]
      _ ≤ _ := by gcongr
  · rw [Real.rpow_neg hu.le, Real.rpow_two, ← div_eq_mul_inv]
    gcongr
  · rw [show -k-1-θ = -(k+θ)-1 by ring, mul_assoc (B*ε), hPower, ← mul_div_assoc]
    gcongr

private theorem radiusDerivativeWeights {ru rvv ruu ruvv r u X Cr A C ε k θ loss : ℝ}
    (hr : 0 ≤ r) (hu : 0 < u) (hX : 1 ≤ X)
    (hCr : Cr ≤ C) (hA : A ≤ C) (hA2 : 2*A ≤ C) (hC : 0 ≤ C)
    (hε : 0 ≤ ε) (hLoss : loss = 4*θ) (hθLoss : θ ≤ loss)
    (hRu : ru ≤ Cr*ε*r*u)
    (hRuSharp : ru ≤ 2*(A*ε)*r^2*X^(k+loss))
    (hRvv : rvv ≤ A*ε*r*X^(k+1+θ))
    (hRuu : ruu ≤ Cr*ε*u^(1-4*θ))
    (hRuvv : ruvv ≤ A*ε*X^(k+1+θ)) :
    ru ≤ C*ε*min (r^2*X^(k+loss)) (r*u) ∧
    rvv ≤ C*ε*r*X^(k+1+loss) ∧ ruu ≤ C*ε*u^(1-loss) ∧ ruvv ≤ C*ε*X^(k+1+loss) := by
  refine ⟨?_, hRvv.trans (by gcongr), hRuu.trans (by rw [hLoss]; gcongr),
    hRuvv.trans (by gcongr)⟩
  rw [mul_min_of_nonneg _ _ (mul_nonneg hC hε)]
  refine le_min (hRuSharp.trans ?_) (hRu.trans ?_)
  · calc
      _ = (2*A)*ε*(r^2*X^(k+loss)) := by ring
      _ ≤ _ := by gcongr
  · rw [mul_assoc (Cr*ε)]
    gcongr

/-- Region I pointwise scalar and radius differences under the audited
difference-bootstrap interface. -/
theorem P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv_of_skel
    (h_P_region_i_epsilon_proposition_c2_difference_bootstrap :
      Skel.P_region_i_epsilon_proposition_c2_difference_bootstrap) :
    Skel.P_region_i_epsilon_proposition_c2_pointwise_difference_in_uv := by
  intro n hn Λ hΛ
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hc := (b0Par_c_pos n hn).ne'
  obtain ⟨Ugeom, hUgeom, Hgeom⟩ := regionIEpsilon_subset_original hc hΛ
  obtain ⟨Ujet, hUjet, Htube⟩ := regionIEpsilon_centreTube (Λ := Λ) hc
  obtain ⟨Uord, hUord, Hord⟩ := epsilonRegion_uniform_order hn hΛ
  obtain ⟨η₀, hη₀, Hvalues⟩ := regionIEpsilon_pointwiseValuesAndOutgoingRadius_of_skel
    h_P_region_i_epsilon_proposition_c2_difference_bootstrap n hn Λ hΛ
  refine ⟨min η₀ 1, lt_min hη₀ (by norm_num), ?_⟩
  intro η hη
  have hη1 : η ∈ Ioc (0 : ℝ) 1 := ⟨hη.1, hη.2.trans (min_le_right _ _)⟩
  obtain ⟨Uv, hUv, ev, hev, hcap, Cv, hCv, Hv⟩ := Hvalues η
    ⟨hη.1, hη.2.trans (min_le_left _ _)⟩
  obtain ⟨Ur, hUr, er, her, Cr, hCr, Hr⟩ := FrontierRR.rr63D_constructedSourceContract hn hΛ hη1
  obtain ⟨Cd, hCd, _, _, Ud, hUd, ed, hed, _, Hd⟩ := RiEps.rieDU_source hn hΛ hη1
  let U := min Uv (min Ur (min Ud (min Ugeom (min Ujet Uord))))
  let e := min ev (min er (min ed (1/16 : ℝ)))
  let θ := η/(40*(n : ℝ))
  have hθ : 0 < θ := div_pos hη1.1 (by positivity)
  let C := Cv + 4*(Cr + Cr*θ⁻¹ + Cr*θ⁻¹^2 + Cd*θ⁻¹)
  have hC : 0 < C := by dsimp [C]; positivity
  have hCvC : Cv ≤ C := by dsimp only [C]; exact le_add_of_nonneg_right (by positivity)
  have hrθ : 0 ≤ Cr*θ⁻¹ := by positivity
  have hrθ₂ : 0 ≤ Cr*θ⁻¹^2 := by positivity
  have hdθ : 0 ≤ Cd*θ⁻¹ := by positivity
  have hCrC : Cr ≤ C := by dsimp only [C]; linarith only [hCv, hCr, hrθ, hrθ₂, hdθ]
  have hCrθC : 2*(Cr*θ⁻¹) ≤ C := by dsimp only [C]; linarith only [hCv, hCr, hrθ, hrθ₂, hdθ]
  have hCrθC' : Cr*θ⁻¹ ≤ C := by linarith only [hCrθC, hrθ]
  have hCrθ₂C : Cr*θ⁻¹^2 ≤ C := by dsimp only [C]; linarith only [hCv, hCr, hrθ, hrθ₂, hdθ]
  have hCdθC : Cd*θ⁻¹ ≤ C := by dsimp only [C]; linarith only [hCv, hCr, hrθ, hrθ₂, hdθ]
  have hCr4C : 4*Cr ≤ C := by dsimp only [C]; linarith only [hCv, hrθ, hrθ₂, hdθ]
  refine ⟨U, lt_min hUv (lt_min hUr (lt_min hUd.1 (lt_min hUgeom (lt_min hUjet.1 hUord.1)))),
    e, lt_min hev (lt_min her (lt_min hed.1 (by norm_num))), (min_le_left _ _).trans hcap,
    C, hC, ?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hsol hcenter ε hε c uE cε D S hDB hDE hcB hcE
    hTrace hLog δφ δr α e₁ loss p hp
  have liftU {a : ℝ} (ha : U ≤ a) : uIn ∈ Ico (-a) 0 :=
    ⟨(neg_le_neg ha).trans hu.1, hu.2⟩
  have liftE {a : ℝ} (ha : e ≤ a) : ε ∈ Ioo 0 (min a (eps1 uIn)) :=
    ⟨hε.1, hε.2.trans_le (min_le_min_right _ ha)⟩
  have hε16 := liftE (a := 1/16) (by simp [e,min_le_iff])
  have hεHalf : ε ∈ Ioc (0 : ℝ) (1/2) :=
    ⟨hε.1, (hε16.2.trans_le (min_le_left _ _)).le.trans (by norm_num)⟩
  have hcSq : c^2 = (2*(n : ℝ)-1)/(2*(n : ℝ)) := b0c_sq_eq n hn
  have hcSq' : c^2 = 1-1/(2*(n : ℝ)) := b0Par_c_sq n hn
  have hcLo : (7/8 : ℝ) ≤ c^2 := by
    rw [hcSq']
    linarith only [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 8)
      (show (8 : ℝ) ≤ 2*(n : ℝ) by linarith)]
  have hLoss : loss = 4*θ := by dsimp [loss, θ]; ring
  have hθLoss : θ ≤ loss := by rw [hLoss]; linarith only [hθ]
  have hLoss0 : 0 ≤ loss := by rw [hLoss]; positivity
  have hcε0 : cε ≠ 0 := mul_ne_zero (by linarith only [hεHalf.2]) hc
  have hUneg := uEps_neg hε.1
  obtain ⟨hIn, _, hClose⟩ := Hord c hcSq uIn (liftU (by simp [U,min_le_iff])) ε hε16
  obtain ⟨_, _, h, hh, htube⟩ := Htube uIn (liftU (by simp [U,min_le_iff]))
    ε hεHalf (hε.2.trans_le (min_le_right _ _))
  have hsub : D ⊆ S.domain := hDB.symm ▸
    Hgeom uIn (liftU (by simp [U,min_le_iff])) ε hεHalf
  have hK : 0 < curveCoeffEps c Λ 0 := by
    unfold curveCoeffEps
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  obtain ⟨T, hTB, hTE, _, _, _, hdTB, hdTE, _, _, _, hRR⟩ := Hr c hcSq uIn
    (liftU (by simp [U,min_le_iff])) ε (liftE (by simp [e,min_le_iff]))
  have hsubT : D ⊆ T.domain := by
    intro q hq
    have hqB := hDB ▸ hsub hq
    rw [hTB]
    refine ⟨hqB.1, hqB.2.1, hqB.2.2.1, hqB.2.2.2.trans (neg_le_neg ?_)⟩
    exact mul_le_mul_of_nonneg_right (by linarith only [hK]) (by positivity)
  obtain ⟨hR, hF, hDr⟩ := prescribedDifferences_eq hΛ hK (by positivity) hUneg hIn.le S T
    hDB hTB hDE hTE hsub hsubT hcB hdTB (hDE.symm ▸ hcE) hdTE
  have rows := hTE ▸ hRR
  have hDU := hTE ▸ Hd c hcSq uIn (liftU (by simp [U,min_le_iff])) ε
    (liftE (by simp [e,min_le_iff])) T hTB hTE hdTB hdTE
  have hFv : EqOn (partialV D δφ) (partialV D (scalarDifference T.phi T.phiEps ε)) D :=
    fun _ hq => partialV_congr hF hq
  have hFu : EqOn (partialU D δφ) (partialU D (scalarDifference T.phi T.phiEps ε)) D :=
    fun _ hq => partialU_congr hF hq
  have hFvv : EqOn (partialV D (partialV D δφ))
      (partialV D (partialV D (scalarDifference T.phi T.phiEps ε))) D :=
    fun _ hq => partialV_congr hFv hq
  have hDrv : EqOn (partialV D δr) (partialV D (radiusDifference T.radius T.radiusEps)) D :=
    fun _ hq => partialV_congr hDr hq
  have hDru : EqOn (partialU D δr) (partialU D (radiusDifference T.radius T.radiusEps)) D :=
    fun _ hq => partialU_congr hDr hq
  have hDrvv : EqOn (partialV D (partialV D δr))
      (partialV D (partialV D (radiusDifference T.radius T.radiusEps))) D :=
    fun _ hq => partialV_congr hDrv hq
  have hData (q : ℝ × ℝ) (hq : q ∈ D) :
      q.1 < 0 ∧ q.2 < 0 ∧ 1 ≤ |q.1/q.2| ∧ 0 ≤ S.radius q := by
    have hqB := hDB ▸ hsub hq
    have hv := hqB.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hqB.2.1.ne) _)))
    have hX : 1 ≤ |q.1/q.2| := by
      rw [abs_div, one_le_div (abs_pos.mpr hv.ne), abs_of_neg hv, abs_of_neg hqB.2.1]
      exact neg_le_neg hqB.2.2.1
    exact ⟨hqB.2.1, hv, hX, (hcB.1 q (hsub hq)).1⟩
  have jets := regionIEpsilon_centreJetsOnRegion S hΛ hε.1 hcε0 hDB hcB
    hDE hcE hsub hIn hUneg h hh htube
  obtain ⟨hφVal, hrVal, hrV⟩ := Hv uIn (liftU (by simp [U,min_le_iff])) V₀ hV₀ Ωb rb φb
    hsol hcenter ε (liftE (by simp [e,min_le_iff])) S hDB hDE hcB hcE hTrace hLog p hp
  intro r u v X Z
  obtain ⟨hu0, hv0, hX, hr0⟩ := hData p hp
  have huPos : 0 < u := abs_pos.mpr hu0.ne
  have hvPos : 0 < v := abs_pos.mpr hv0.ne
  have he0 := hε.1.le
  have hZ0 : 0 ≤ Z := by dsimp [Z]; positivity
  have expandZ (q : ℝ × ℝ) (hq : q ∈ D) :
      |q.1|^(c^2-1/2)*|q.2|^(-c^2-1/2)*|q.1/q.2|^loss =
        |q.1|^(c^2-1/2+loss)*|q.2|^(-(c^2-1/2+loss)-1) := by
    obtain ⟨huq, hvq, _, _⟩ := hData q hq
    rw [abs_div, splitWeight (abs_pos.mpr huq.ne) (abs_pos.mpr hvq.ne)]
    rw [show -c^2-1/2-loss = -(c^2-1/2+loss)-1 by ring]
  have addθ (q : ℝ × ℝ) (hq : q ∈ D) :
      |q.1|^(c^2-1/2+θ)*|q.2|^(-c^2-1/2-θ) ≤
        |q.1|^(c^2-1/2)*|q.2|^(-c^2-1/2)*|q.1/q.2|^loss := by
    obtain ⟨huq, hvq, hXq, _⟩ := hData q hq
    rw [← splitWeight (abs_pos.mpr huq.ne) (abs_pos.mpr hvq.ne) (c^2-1/2) (-c^2-1/2) θ,
      ← abs_div]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hXq (by rw [hLoss]; linarith only [hθ])) (by positivity)
  have hMixed (q : ℝ × ℝ) (hq : q ∈ D) :
      |partialU D (partialV D δr) q| ≤ (Cr*θ⁻¹)*ε*S.radius q*|q.1/q.2|^(c^2+loss) ∧
      |partialU D (partialV D δφ) q| ≤
        Cr*ε*S.radius q*(|q.1|^(c^2-1/2)*|q.2|^(-c^2-1/2)*|q.1/q.2|^loss) := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hRuV, _, _, _, _, _, _, _, _, _, _, hFuV, _⟩ :=
      rows q hq
    obtain ⟨_, _, hXq, hRq⟩ := hData q hq
    have hW : |q.1/q.2|^(c^2+θ) ≤ |q.1/q.2|^(c^2+loss) :=
      Real.rpow_le_rpow_of_exponent_le hXq (by rw [hLoss]; linarith only [hθ])
    constructor
    · rw [partialU_congr hDrv hq]
      refine hRuV.trans ?_
      change Cr*ε*θ⁻¹*T.radius q*|q.1/q.2|^(c^2+θ) ≤ _
      rw [← hR hq]
      calc
        _ = (Cr*θ⁻¹)*ε*S.radius q*|q.1/q.2|^(c^2+θ) := by ring
        _ ≤ _ := by gcongr
    · rw [partialU_congr hFv hq, hR hq, hLoss]
      exact hFuV.trans_eq (by ring)
  have hsE : IsDoubleNullSolution 3 Λ D S.OmegaEpsSq S.radiusEps S.phiEps :=
    hDE ▸ S.solutionEps
  have hrReg : ContDiffOn ℝ 2 S.radius D := (S.solution.2.2.2.1.of_le (by norm_num)).mono hsub
  have hδrReg : ContDiffOn ℝ 2 δr D := (hsE.2.2.2.1.of_le (by norm_num)).sub hrReg
  have hδφReg : ContDiffOn ℝ 2 δφ D := (hsE.2.2.2.2.1.of_le (by norm_num)).sub
    (contDiffOn_const.mul ((S.solution.2.2.2.2.1.of_le (by norm_num)).mono hsub))
  have hRvB : ∀ q ∈ S.domain, 1/2 ≤ partialV S.domain S.radius q :=
    hDB.symm ▸ regionIEpsilon_backgroundRadiusV hΛ (hDB ▸ S.solution) (hDB ▸ hcB)
  have hRv (q : ℝ × ℝ) (hq : q ∈ D) : 1/2 ≤ partialV D S.radius q := by
    rw [Model2.partialV_subset hsub hsE.2.1 hq
      (S.solution.2.2.2.1.differentiableOn (by norm_num) _ (hsub hq))]
    exact hRvB q (hsub hq)
  have hseg (t : ℝ) (ht : t ∈ Icc p.1 p.2) : (p.1,t) ∈ D :=
    ⟨hp.1,hp.2.1,ht.1,ht.2.trans hp.2.2.2⟩
  have hdiag := hseg p.1 ⟨le_rfl,hp.2.2.1⟩
  have hzeroR : partialU D δr (p.1,p.1) = 0 := by
    simpa using jets p.1 hdiag δr (mem_insert_of_mem _ (mem_insert _ _)) 1 0 (by decide)
  have hzeroF : partialU D δφ (p.1,p.1) = 0 := by
    simpa using jets p.1 hdiag δφ (mem_insert _ _) 1 0 (by decide)
  obtain ⟨hgap,hmono⟩ := regionIEpsilon_radiusSegment hsE.2.1 hrReg hp.2.2.1 hseg
    ((hcB.1 _ (hsub hdiag)).2.mpr rfl) hRv
  have hru1 := regionIEpsilon_incoming_radius hsE.2.1 hClose hδrReg hp.2.2.1 hv0
    hseg hzeroR (K := (Cr*θ⁻¹)*ε) (by positivity) (add_nonneg (sq_nonneg _) hLoss0) hr0
    hgap hmono (fun t ht => (hMixed (p.1,t) (hseg t ht)).1)
  have hfu2 := regionIEpsilon_incoming_scalar hsE.2.1 hClose hδφReg hp.2.2.1 hv0
    hseg hzeroF (K := Cr*ε) (by positivity)
    (show (1/4 : ℝ) ≤ c^2-1/2+loss by linarith only [hcLo,hLoss0]) hr0 hmono
    (fun t ht => by
      have H := (hMixed (p.1,t) (hseg t ht)).2
      rw [expandZ (p.1,t) (hseg t ht)] at H
      exact H.trans_eq (by ring))
  have hZV : Z*v = u^(c^2-1/2+loss)*v^(-(c^2-1/2+loss)) := by
    dsimp only [Z]
    rw [expandZ p hp]
    change u^(c^2-1/2+loss)*v^(-(c^2-1/2+loss)-1)*v = _
    conv_lhs => arg 2; rw [← Real.rpow_one v]
    rw [mul_assoc, ← Real.rpow_add hvPos]
    rw [show -(c^2-1/2+loss)-1+1 = -(c^2-1/2+loss) by ring]
  have hfu2' : |partialU D δφ p| ≤ (4*Cr)*ε*(r*Z*v) := by
    refine hfu2.trans_eq ?_
    calc
      _ = (4*Cr)*ε*r*(u^(c^2-1/2+loss)*v^(-(c^2-1/2+loss))) := by
        change 4*(Cr*ε)*r*u^(c^2-1/2+loss)*v^(-(c^2-1/2+loss)) = _
        ring
      _ = _ := by rw [← hZV]; ring
  obtain ⟨_, _, _, hRu, _, _, hFuA, hFvA, _, _, hRvvBound, _, _,
    _, hFValZ, hFvZ, hFuZ, _, hFvvBound, hFuvv, _, hRuvv, hRuu, _⟩ := rows p hp
  have weakenF : u^(c^2-1/2+θ)*v^(-c^2-1/2-θ) ≤ Z := addθ p hp
  have hbaseZ : 0 ≤ u^(c^2-1/2+θ)*v^(-c^2-1/2-θ) := by positivity
  have hXEq : u/v = X := (abs_div p.1 p.2).symm
  have hScalarValue := scalarValueWeight hr0 huPos hvPos hbaseZ weakenF
    hCvC hCrθC' hC.le he0 hφVal (by
      rw [hF hp, hR hp, ← mul_right_comm Cr ε θ⁻¹]
      exact hFValZ)
  obtain ⟨hScalarU, hScalarV, hScalarV'⟩ := scalarFirstWeights
    (fu := |partialU D δφ p|) (fv := |partialV D δφ p|) (k := c^2) (e₁ := e₁)
    hr0 huPos hvPos hX hXEq hbaseZ weakenF hCrC hCrθC' hCr4C hC.le he0 hLoss hθLoss
    (by rw [hFu hp]; exact hFuA)
    (by
      rw [hFu hp, hR hp, ← mul_assoc ((Cr*θ⁻¹)*ε), ← mul_right_comm Cr ε θ⁻¹]
      exact hFuZ)
    hfu2'
    (by
      rw [hFv hp, hR hp, ← mul_assoc ((Cr*θ⁻¹)*ε), ← mul_right_comm Cr ε θ⁻¹]
      exact hFvZ)
    (by rw [hFv hp]; exact hFvA)
  obtain ⟨hScalarVV, hScalarUU, hScalarUVV⟩ := scalarSecondWeights
    (fvv := |partialV D (partialV D δφ) p|) (fuu := |partialU D (partialU D δφ) p|)
    (fuvv := |partialU D (partialV D (partialV D δφ)) p|) (k := c^2)
    hr0 huPos hvPos hX hXEq hCrC hCdθC hCrθ₂C hC.le he0 hLoss hθLoss
    (by rw [hFvv hp, hR hp]; exact hFvvBound)
    (by rw [partialU_congr hFu hp, ← mul_right_comm Cd ε θ⁻¹]; exact (hDU p hp).1)
    (by rw [partialU_congr hFvv hp, ← mul_right_comm Cr ε (θ⁻¹^2)]; exact hFuvv)
  obtain ⟨hRadiusU, hRadiusVV, hRadiusUU, hRadiusUVV⟩ := radiusDerivativeWeights
    (ru := |partialU D δr p|) (rvv := |partialV D (partialV D δr) p|)
    (ruu := |partialU D (partialU D δr) p|)
    (ruvv := |partialU D (partialV D (partialV D δr)) p|) (k := c^2)
    hr0 huPos hX hCrC hCrθC' hCrθC hC.le he0 hLoss hθLoss
    (by rw [hDru hp, hR hp]; exact hRu)
    hru1
    (by rw [hDrvv hp, hR hp, ← mul_right_comm Cr ε θ⁻¹]; exact hRvvBound)
    (by rw [partialU_congr hDru hp]; exact hRuu)
    (by rw [partialU_congr hDrvv hp, ← mul_right_comm Cr ε θ⁻¹]; exact hRuvv)
  have hValRadius : |δr p| ≤ C*ε*min (r^3*X^(c^2+loss)) (r^2*u) :=
    hrVal.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCvC he0)
      (le_min (by positivity) (by positivity)))
  exact ⟨hScalarValue, hScalarU, hScalarV, hScalarV',
    (hMixed p hp).2.trans (by dsimp only [Z,r]; gcongr),
    hScalarVV, hScalarUU, hScalarUVV, hValRadius, hRadiusU,
    hrV.trans (by dsimp only [X,r]; gcongr),
    (hMixed p hp).1.trans (by dsimp only [X,r]; gcongr),
    hRadiusVV, hRadiusUU, hRadiusUVV⟩

end CriticalCollapse.Cond
