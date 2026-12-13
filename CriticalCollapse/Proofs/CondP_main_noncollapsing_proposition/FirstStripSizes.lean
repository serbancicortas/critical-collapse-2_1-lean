module

public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.FirstStripIncoming
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.LowerChart
public import CriticalCollapse.Proofs.EpsChainB.NegativePowerChart

@[expose] public section

namespace CriticalCollapse.Cond

open Set B0 DoubleNull Elem Geom LocRi191 NCData RrChainC Rrx294 EpsChainB

set_option autoImplicit false

def MainNoncollapsingFirstStripSizes (C d m : ℝ) (T : Set (ℝ × ℝ))
    (Ω r : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ T,
      let γ : ℝ × ℝ → ℝ := lapseGamma T Ω r
      C⁻¹ * |p.1| ≤ r p ∧ r p ≤ C * |p.1| ∧
      C⁻¹ * (|p.1| ^ 2 + |p.2| ^ (2 * m - 1) * |p.1| ^ (-d ^ 2))⁻¹ ≤ γ p ∧
      γ p ≤ C * (|p.1| ^ 2 + |p.2| ^ (2 * m - 1) * |p.1| ^ (-d ^ 2))⁻¹ ∧
      C⁻¹ * |p.1| ^ (d ^ 2) ≤ Ω p ∧ Ω p ≤ C * |p.1| ^ (d ^ 2)

/-- Radius, lapse and quotient-lapse bounds in the literal power chart of
M2. The audited first-strip development is matched to the same lower
restriction of the full-width solution used by M1. -/
theorem mainNoncollapsing_firstStripSizes
    (hFirst : Skel.P_region_ii_epsilon_part_1_proposition)
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    let c : ℝ := b0c n
    ∃ (η₀ : ℝ), η₀ > 0 ∧ ∀ η ∈ Ioo (0 : ℝ) η₀, ∀ Cbg > (0 : ℝ),
    ∃ (U VStar C : ℝ), U > 0 ∧ VStar > 0 ∧ C > 0 ∧ ∀ a ∈ Ico (-U) 0, ∀ V₀ ∈ Ioc 0 VStar,
    ∀ Ω r φ ΩV rV φV : ℝ × ℝ → ℝ,
    IsSection3to5Background n c Λ a V₀ Cbg Ω r φ ΩV rV φV →
    ∃ (ε₀ : ℝ), ε₀ > 0 ∧ ∀ ε ∈ Ioo 0 ε₀,
    let t := uEpsVal ε
    let d := (1-ε)*c
    let v := vCurve d Λ t
    let m : ℝ := 1 / (2 * (1 - d ^ 2))
    let S := regionIIEpsS1Set c Λ a ε
    let F := fun p : ℝ × ℝ => (p.1,coordVEpsMap c ε p.2)
    let T : Set (ℝ × ℝ) := F '' S
    ∀ (X : ℝ), X ≥ v → ∀ ΩD rD φD : ℝ × ℝ → ℝ,
    ∀ dev : BackwardDevelopment 3 Λ (kM a t X) (dataM a t X) centerLine (phiCenterLog d) ΩD rD φD,
    dev.domain = kM a t X →
    (∀ w ∈ Icc t v, dev.radius (t,w) = r (t,w) ∧ dev.scalar (t,w) = (1-ε) * φ (t,w)) →
    ∀ (Ω' r' : ℝ × ℝ → ℝ),
    (∀ p : ℝ × ℝ, p ∈ S → r' (F p) = dev.radius p) →
    (∀ p : ℝ × ℝ, p ∈ S → Ω' (F p) =
      2 * m * |coordVEpsMap c ε p.2| ^ (2 * m - 1) * dev.lapse p) →
    MainNoncollapsingFirstStripSizes C d m T Ω' r' := by
  intro c
  obtain ⟨_,_,_,_,_,_,Cr,hCr,_,_,lo,hlo,hi,hhi,_,_,_,_,_,_,_,_,η₀,hη₀,_,hApply⟩ :=
    hFirst n hn c (b0Par_c_pos n hn) (b0c_sq_eq n hn) Λ hΛ
  refine ⟨η₀,hη₀,?_⟩
  intro η hη Cbg hCbg
  obtain ⟨_,_,US,hUS,VStar,hVStar,_,_,_,hBuild⟩ := hApply η ⟨hη.1,hη.2.le⟩ Cbg hCbg
  let U := min US (min (1/2) ((4*Cr)⁻¹))
  let C := max 4 (max lo⁻¹ hi)
  have h4C : 4 ≤ C := le_max_left _ _
  have hCpos : 0 < C := (by norm_num : (0 : ℝ) < 4).trans_le h4C
  have hLo : C⁻¹ ≤ lo := by
    have h1 : lo⁻¹ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr hlo) h1
  have hHi : hi ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hU : 0 < U := lt_min hUS (lt_min (by norm_num) (inv_pos.mpr (mul_pos (by norm_num) hCr)))
  refine ⟨U,VStar,C,hU,hVStar,hCpos,?_⟩
  intro a ha V₀ hV₀ Ω r φ ΩV rV φV hBg
  have haUS : a ∈ Ico (-US) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans ha.1,ha.2⟩
  have haHalf : -(1/2 : ℝ) ≤ a :=
    (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans ha.1
  obtain ⟨_,_,hBgApply⟩ := hBuild a haUS
  obtain ⟨ε₀,hε₀,hεB,_,_,hFam⟩ := hBgApply V₀ hV₀ Ω r φ ΩV rV φV hBg
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hε t d v m S F T X hX ΩD rD φD dev hd hTrace Ω' r' hFieldsR hFieldsO
  obtain ⟨hcε,_,_,_,_,_,_,_,_,e,_,_,_,_,_,hED,hES,hSolE,hSolS,hSolP,_,hRad,hRawR,hRaw,_,source,z,hz,
    hSrcD,hSrcE,_,hSrcR,hSrcP,_,hER,hEP,hTail⟩ := hFam ε hε
  have ht : t < 0 := uEps_neg hε.1
  have hat : a < t := ((bn01_between_iff ha.2 (by linarith) hε.1).mpr
      (hε.2.trans_le (hεB.trans (min_le_right _ _)))).1
  have hce : 0 < cEps c ε := (half_pos (b0Par_c_pos n hn)).trans_le hcε.1
  have hd₂ : d ^ 2 < 1 :=
    (pow_le_pow_left₀ hce.le hcε.2 2).trans_lt (b0Par_c_sq_mem n hn).1.2
  let b := 1 - d ^ 2
  have hb : 0 < b := sub_pos.mpr hd₂
  have heV : epsilonSeam c Λ ε = v := congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε) t
  have htv : t < v := heV ▸ source.hab
  have hv : v < 0 := heV ▸ vCurveEps_neg c Λ ε t hΛ hce.ne' ht
  have hSub : kM a t v ⊆ dev.domain := by
    rw [hd]
    exact fun _ hp => ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hX⟩
  have hSub' : kM a t (epsilonSeam c Λ ε) ⊆ dev.domain := heV.symm ▸ hSub
  obtain ⟨heDom,hOEq,hREq,hPEq⟩ := mainNoncollapsing_firstStripMatching_of_source
    hΛ hat source.hab (heV.symm ▸ hX) dev e hSub' hED source
    (hSrcE.symm ▸ hER) (hSrcE.symm ▸ hEP) (hSrcD.symm ▸ hSrcR) (hSrcD.symm ▸ hSrcP)
    (fun w hw => hTrace w (heV ▸ hw))
  let S₀ := firstStrip c Λ a ε
  have hSEq : S₀ = S := by
    ext p
    simp only [S₀,firstStrip,NCData.regionIIEps,S,regionIIEpsS1Set,Set.mem_ofPred_eq,
      Eps290.vCurveEps_eq_vCurve, heV]
    exact ⟨fun hp => ⟨hp.1.1,hp.1.2.1,hp.1.2.2.1,hp.2⟩,
      fun hp => ⟨⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.trans hv.le⟩,hp.2.2.2⟩⟩
  let F₀ := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
  let T₀ := F₀ '' S₀
  let w := fun p : ℝ × ℝ => (p.1,negativePowerChart b⁻¹ p.2)
  let L := fun p => e.lapse (w p) / (b * (-(w p).2) ^ (b-1))
  let R := e.radius ∘ w
  have hmP : 2 * m = b⁻¹ := by
    dsimp only [m,b]
    field_simp [sub_ne_zero.mpr hd₂.ne]
  have hmInv : 1 / (2*m) = b := by rw [hmP,one_div,inv_inv]
  have hF (p : ℝ × ℝ) (hp : p ∈ S) : F p = F₀ p := by
    have hneg := hp.2.2.2.trans_lt hv
    have hLabel : coordVEpsMap c ε p.2 = negativePowerChart b p.2 := by
      change -|p.2| ^ (1 / (2*m)) = -(-p.2)^b
      rw [hmInv,abs_of_neg hneg]
    exact Prod.ext rfl hLabel
  have hTEq : T = T₀ := by
    change F '' S = F₀ '' S₀
    rw [hSEq]
    exact image_congr hF
  have hFields₀ : EqOn R r' T₀ ∧ EqOn L Ω' T₀ := by
    have hPull (p : ℝ × ℝ) (hp : p ∈ S₀) : w (F₀ p) = p := by
      have hn := (hSEq ▸ hp).2.2.2.trans_lt hv
      exact Prod.ext rfl (negativePowerChart_inverse hb.ne' hn)
    have hMem (p : ℝ × ℝ) (hp : p ∈ S₀) : p ∈ kM a t (epsilonSeam c Λ ε) :=
      e.sub (hES hp)
    constructor
    · rintro q ⟨p,hp,rfl⟩
      rw [show R (F₀ p) = e.radius p from congrArg e.radius (hPull p hp), ← hF p (hSEq ▸ hp),
        hFieldsR p (hSEq ▸ hp), hREq (hMem p hp)]
    · rintro q ⟨p,hp,rfl⟩
      have hn := (hSEq ▸ hp).2.2.2.trans_lt hv
      have hB : b * (2*m-1) = 1-b := by rw [hmP]; field_simp
      have hPow : |(F₀ p).2| ^ (2*m-1) = (-p.2) ^ (1-b) := by
        change |-(-p.2)^b|^(2*m-1) = _
        rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hn.le) _),
          ← Real.rpow_mul (neg_nonneg.mpr hn.le), hB]
      have hDenom : b * (-p.2)^(b-1) ≠ 0 :=
        (mul_pos hb (Real.rpow_pos_of_pos (neg_pos.mpr hn) _)).ne'
      change e.lapse (w (F₀ p)) / (b * (-(w (F₀ p)).2)^(b-1)) = Ω' (F₀ p)
      have hLabel := congrArg Prod.snd (hF p (hSEq ▸ hp))
      rw [hPull p hp, ← hF p (hSEq ▸ hp), hFieldsO p (hSEq ▸ hp),
        show coordVEpsMap c ε p.2 = (F₀ p).2 from hLabel, hPow, hOEq (hMem p hp), hmP, ← neg_sub b 1,
        Real.rpow_neg (neg_nonneg.mpr hn.le)]
      field_simp
  unfold MainNoncollapsingFirstStripSizes
  intro q hq γ
  have hq₀ : q ∈ T₀ := hTEq ▸ hq
  have hqImage := hq₀
  obtain ⟨p,hp,hpq⟩ := hqImage
  have hpS : p ∈ S := hSEq ▸ hp
  have ⟨hR,hO⟩ := hFields₀
  have hV : partialV T₀ R q = partialV T r' q := by
    exact (partialV_congr hR hq₀).trans (congrArg (fun A => partialV A r' q) hTEq.symm)
  obtain ⟨⟨hGlo,hGhi⟩,_,hOlo,hOhi⟩ := hRaw q hq₀
  have hEqGamma : L q / partialV T₀ R q = γ q := by rw [hV,hO hq₀]; rfl
  change lo * (|q.2| ^ (2*m-1) * |q.1| ^ (-d^2) + |q.1| ^ 2)⁻¹ ≤
    L q / partialV T₀ R q at hGlo
  change L q / partialV T₀ R q ≤
    hi * (|q.2| ^ (2*m-1) * |q.1| ^ (-d^2) + |q.1| ^ 2)⁻¹ at hGhi
  change lo * |q.1| ^ (d^2) ≤ L q at hOlo
  change L q ≤ hi * |q.1| ^ (d^2) at hOhi
  rw [hEqGamma] at hGlo hGhi
  rw [hO hq₀] at hOlo hOhi
  have hRBound := (hRad p hp).2.2.2.2.1
  have hRP : r' q = e.radius p := by
    rw [← hR hq₀, ← hpq]
    exact congrArg e.radius (Prod.ext rfl (negativePowerChart_inverse hb.ne' (hpS.2.2.2.trans_lt hv)))
  have hpNeg : p.1 < 0 := hpS.2.1.trans_lt ht
  have hpU : |p.1| ≤ U := by rw [abs_of_neg hpNeg]; exact neg_le.mp (ha.1.trans hpS.1)
  have hpHalf : |p.1| ≤ 1 := by rw [abs_of_neg hpNeg]; linarith only [haHalf,hpS.1]
  have hpSmall : |p.1| ≤ (4 * Cr)⁻¹ :=
    hpU.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hSize : Cr * |p.1| ^ (d ^ 2 + 2) ≤ |p.1| / 4 := by
    have hCoeff : Cr * |p.1| ≤ 1/4 := by
      have hBound : |p.1| ≤ 1 / (4 * Cr) := by simpa only [one_div] using hpSmall
      have h := (le_div_iff₀ (show 0 < 4 * Cr by positivity)).mp hBound
      nlinarith only [h]
    rw [Real.rpow_add (abs_pos.mpr hpNeg.ne), Real.rpow_two]
    calc
      _ ≤ Cr * (1 * |p.1| ^ 2) := by
        gcongr
        exact Real.rpow_le_one (abs_nonneg _) hpHalf (sq_nonneg _)
      _ = (Cr * |p.1|) * |p.1| := by ring
      _ ≤ _ := by simpa only [div_eq_mul_inv, one_mul, mul_comm] using
        mul_le_mul_of_nonneg_right hCoeff (abs_nonneg p.1)
  have hRadius := abs_le.mp (hRBound.trans hSize)
  have hSame : |q.1| = |p.1| := by
    calc
      _ = |(F₀ p).1| := congrArg (fun z : ℝ × ℝ => |z.1|) hpq.symm
      _ = _ := rfl
  rw [Real.rpow_two] at hGlo hGhi
  have hWeight : 0 ≤ (|q.2| ^ (2*m-1) * |q.1| ^ (-d^2) + |q.1| ^ (2 : ℕ))⁻¹ := by
    positivity
  have hInv4 : C⁻¹ ≤ (4 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h4C
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [hRP,hSame]
    exact (mul_le_mul_of_nonneg_right hInv4 (abs_nonneg _)).trans (by linarith)
  · rw [hRP,hSame]
    exact (show e.radius p ≤ 4 * |p.1| by linarith [abs_nonneg p.1]).trans
      (mul_le_mul_of_nonneg_right h4C (abs_nonneg _))
  · rw [add_comm]
    exact (mul_le_mul_of_nonneg_right hLo hWeight).trans hGlo
  · rw [add_comm]
    exact hGhi.trans (mul_le_mul_of_nonneg_right hHi hWeight)
  · exact (mul_le_mul_of_nonneg_right hLo (by positivity)).trans hOlo
  · exact hOhi.trans (mul_le_mul_of_nonneg_right hHi (by positivity))

end CriticalCollapse.Cond
