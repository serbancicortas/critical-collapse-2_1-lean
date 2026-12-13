module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.StructuralExistence
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.FullConeBackground
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.QuantitativeBounds
public import CriticalCollapse.Proofs.Skel.RIIE1_E
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.HigherRows
import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.ConeMatching
import CriticalCollapse.Proofs.EpsChainB.RealFirstStripSource
import CriticalCollapse.Proofs.Prio12.FirstStripEnergyIdentities
import CriticalCollapse.Proofs.MiscBGB.CurveInclusion
import CriticalCollapse.Proofs.EpsChainB.PerturbedIndexWindow
import CriticalCollapse.Proofs.RrChainB.OutgoingPowerCalculus
import CriticalCollapse.Proofs.RiiOwnerA.ContinuationGeometry

@[expose] public section

namespace CriticalCollapse.Cond

open Set Geom B0 Elem B0x287 NCData EpsChainB RrChainB RrChainC Rrx294 Prio12 FirstStripCorrected

set_option autoImplicit false

/-- Transfer an absolute-value bound along an identity of derivative readings. -/
private theorem firstStrip_absBoundOfEq {x y bound : ℝ} (h : x = y)
    (hBound : |y| ≤ bound) : |x| ≤ bound :=
  (congrArg abs h).le.trans hBound

/-- Increase a positive estimate constant using the nonnegativity of the bounded quantity. -/
private theorem firstStrip_enlargeBound {x weight K C : ℝ} (hx : 0 ≤ x) (hK : 0 < K)
    (hKC : K ≤ C) (hBound : x ≤ K * weight) : x ≤ C * weight :=
  hBound.trans (mul_le_mul_of_nonneg_right hKC (nonneg_of_mul_nonneg_right (hx.trans hBound) hK))

/-- An increasing outgoing chart identifies the open and closed sides of the seam. -/
private theorem firstStrip_chartSide {S T : Set (ℝ × ℝ)}
    {F G : ℝ × ℝ → ℝ × ℝ} {t σ : ℝ} {q : ℝ × ℝ}
    (hT : T = F '' S) (hq : q ∈ T) (hqσ : q.2 ≠ σ)
    (hlt : ∀ p ∈ S, p.2 < t ↔ (F p).2 < σ)
    (hgt : ∀ p ∈ S, t < p.2 ↔ σ < (F p).2) :
    let left := (G ∘ F) '' (S ∩ Prod.snd ⁻¹' Iic t)
    let right := (G ∘ F) '' (S ∩ Prod.snd ⁻¹' Ici t)
    let leftOpen := (G ∘ F) '' (S ∩ Prod.snd ⁻¹' Iio t)
    let rightOpen := (G ∘ F) '' (S ∩ Prod.snd ⁻¹' Ioi t)
    let side := G '' (T ∩ Prod.snd ⁻¹' (if q.2 < σ then Iio σ else Ioi σ))
    let closed := G '' (T ∩ Prod.snd ⁻¹' (if q.2 < σ then Iic σ else Ici σ))
    (side = leftOpen ∧ closed = left ∧ G q ∈ leftOpen ∧ G q ∈ left) ∨
      (side = rightOpen ∧ closed = right ∧ G q ∈ rightOpen ∧ G q ∈ right) := by
  intro left right leftOpen rightOpen side closed
  have hImage (A D : Set ℝ) (hAD : ∀ x ∈ S, x.2 ∈ A ↔ (F x).2 ∈ D) :
      (G ∘ F) '' (S ∩ Prod.snd ⁻¹' A) = G '' (T ∩ Prod.snd ⁻¹' D) := by
    rw [image_comp, hT]
    congr 1
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨mem_image_of_mem F hx.1,(hAD x hx.1).mp hx.2⟩
    · rintro ⟨⟨x,hx,rfl⟩,hy⟩
      exact ⟨x,⟨hx,(hAD x hx).mpr hy⟩,rfl⟩
  obtain ⟨p,hp,rfl⟩ := hT ▸ hq
  rcases lt_or_gt_of_ne hqσ with h | h
  · have hpLT := (hlt p hp).mpr h
    have hLo : leftOpen = G '' (T ∩ Prod.snd ⁻¹' Iio σ) := hImage _ _ hlt
    have hLc : left = G '' (T ∩ Prod.snd ⁻¹' Iic σ) :=
      hImage _ _ (fun x hx => by simp only [mem_Iic, ← not_lt]; exact not_congr (hgt x hx))
    exact Or.inl ⟨by simp only [side,ite_eq_left h,← hLo],by simp only [closed,ite_eq_left h,← hLc],
      ⟨p,⟨hp,hpLT⟩,rfl⟩,⟨p,⟨hp,hpLT.le⟩,rfl⟩⟩
  · have hpGT := (hgt p hp).mpr h
    have hRo : rightOpen = G '' (T ∩ Prod.snd ⁻¹' Ioi σ) := hImage _ _ hgt
    have hRc : right = G '' (T ∩ Prod.snd ⁻¹' Ici σ) :=
      hImage _ _ (fun x hx => by simp only [mem_Ici, ← not_lt]; exact not_congr (hlt x hx))
    exact Or.inr ⟨by simp only [side,ite_eq_right h.not_gt,← hRo],
      by simp only [closed,ite_eq_right h.not_gt,← hRc],
      ⟨p,⟨hp,hpGT⟩,rfl⟩,⟨p,⟨hp,hpGT.le⟩,rfl⟩⟩

/-- Read the physical fields back from the negative power chart. -/
private theorem firstStrip_powerFieldReadings {b m : ℝ} (hb : 0 < b)
    (hmr : b⁻¹ = 2 * m) {power : ℝ → ℝ} {p : ℝ × ℝ} (hv : p.2 < 0)
    (hpEq : power p.2 = negativePowerChart b p.2) (Ω r φ : ℝ × ℝ → ℝ) :
    let w := fun q : ℝ × ℝ => (q.1, negativePowerChart b⁻¹ q.2)
    let L := fun q => Ω (w q) / (b * (-(w q).2) ^ (b - 1))
    let R := r ∘ w
    let Φ := φ ∘ w
    R (p.1, power p.2) = r p ∧ Φ (p.1, power p.2) = φ p ∧
      L (p.1, power p.2) = 2 * m * |power p.2| ^ (2 * m - 1) * Ω p := by
  intro w L R Φ
  have hInv : w (p.1,power p.2) = p := by
    refine Prod.ext ?_ ?_
    · rfl
    · change negativePowerChart b⁻¹ (power p.2) = p.2
      rw [hpEq]
      exact negativePowerChart_inverse hb.ne' hv
  refine ⟨by simp [R,hInv], by simp [Φ,hInv],?_⟩
  dsimp only [L]
  rw [hInv]
  have hvPos : 0 < -p.2 := neg_pos.mpr hv
  have hExp : b * (2 * m - 1) + (b - 1) = 0 := by
    have hMul : b * (2 * m) = 1 := by rw [← hmr, mul_inv_cancel₀ hb.ne']
    nlinarith only [hMul]
  have hJac : (2 * m * |power p.2| ^ (2 * m - 1)) *
      (b * (-p.2) ^ (b - 1)) = 1 := by
    rw [hpEq, negativePowerChart, abs_neg,
      abs_of_nonneg (Real.rpow_nonneg hvPos.le _), ← Real.rpow_mul hvPos.le]
    calc
      _ = (2 * m * b) * ((-p.2) ^ (b * (2 * m - 1)) * (-p.2) ^ (b - 1)) := by ring
      _ = 1 := by rw [← Real.rpow_add hvPos, hExp, Real.rpow_zero, mul_one, ← hmr,
                     inv_mul_cancel₀ hb.ne']
  apply (div_eq_iff (mul_pos hb (Real.rpow_pos_of_pos hvPos _)).ne').2
  rw [mul_assoc, mul_comm (Ω p), ← mul_assoc, hJac, one_mul]

/-- The outgoing matching point lies in the power chart and has the physical matching time. -/
private theorem firstStrip_powerMatchingPoint {c Λ ε b d t uIn m Kp β : ℝ}
    {T : Set (ℝ × ℝ)} (ht : t < 0) (hΛ : Λ < 0) (hd : 0 < d)
    (hKp : 0 < Kp) (hβ : 0 < β) (hdEq : d = cEps c ε)
    (hPowerEq : ∀ v < 0, firstStripPowerV c ε v = negativePowerChart b v)
    (hCurveChart : ∀ x : ℝ, negativePowerChart b (vCurveEps c Λ ε x) = -(Kp * |x| ^ β))
    (hNegT : MapsTo Prod.snd T (Iio 0))
    (hTpow : T = {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ -(Kp * |q.1| ^ β) ≤ q.2 ∧
      q.2 ≤ -(Kp * |t| ^ β)})
    (hPowerInverse : ∀ v < 0, outgoingPowerInverse m (firstStripPowerV c ε v) = v)
    (q : ℝ × ℝ) (hq : q ∈ T) :
    let uC := fun W : ℝ => -(|W| / Kp) ^ (1 / β)
    (uC q.2, q.2) ∈ T ∧ uC q.2 = uCurve d Λ (-|q.2| ^ (2 * m)) := by
  intro uC
  let VCurve := fun x : ℝ => -(Kp * |x| ^ β)
  obtain ⟨x,⟨hx,hxV⟩,_⟩ := realFirstStrip_matchingPoint ht hKp hβ (hTpow ▸ hq)
  have hxNeg := hx.2.trans_lt ht
  have hxEq : uC q.2 = x := strip2B_realFirstStripMatchingTime hKp hβ hxNeg hxV
  have hd' : cEps c ε ≠ 0 := hdEq ▸ hd.ne'
  have hVNeg := vCurveEps_neg c Λ ε x hΛ hd' hxNeg
  have hInv : -|q.2|^(2*m) = vCurveEps c Λ ε x := by
    have hW : q.2 = firstStripPowerV c ε (vCurveEps c Λ ε x) :=
      hxV.symm.trans ((hPowerEq _ hVNeg).trans (hCurveChart x)).symm
    have hInv := hPowerInverse _ hVNeg
    rw [← hW] at hInv
    simpa only [outgoingPowerInverse, abs_of_neg (hNegT hq)] using hInv
  rw [hxEq]
  refine ⟨hTpow.symm ▸ ⟨(show uIn ≤ q.1 from (hTpow ▸ hq).1).trans hx.1,
    hx.2,hxV.le,(show q.2 ≤ VCurve t from (hTpow ▸ hq).2.2.2)⟩,?_⟩
  rw [hInv, Eps290.vCurveEps_eq_vCurve, ← hdEq]
  exact (Riid288.uCurve_vCurve (sq_pos_of_pos hd) hΛ hxNeg).symm

/-- The corrected RIIE1-E interface attains the physical and power-chart
existence clauses on the same development, for the full-cone background. -/
theorem firstStrip_correctedBasicEstimates_of_riiE1E
    (hExist : Skel.RIIE1_E)
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∃ C > 0,
      ∀ uIn ∈ Ico (-U) 0, ∃ C_in > 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
        HasCenterData (b0D uIn) (phiCenterLog (b0c n))
          (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
        ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
          let c := b0c n
          let t := uEpsVal ε
          let d := (1 - ε) * c
          let m := 1 / (2 * (1 - d ^ 2))
          let I := regionIEpsSet c Λ uIn ε
          let S := regionIIEpsS1Set c Λ uIn ε
          let D := I ∪ S
          let power := coordVEpsMap c ε
          let T := (fun p : ℝ × ℝ => (p.1, power p.2)) '' S
          ∃ Ω r φ L R Φ : ℝ × ℝ → ℝ,
            uIn < t ∧
            IsDoubleNullSolution 3 Λ D Ω r φ ∧
            HasCenterData D (phiCenterLog d) Ω r φ ∧
            (∀ v, (t,v) ∈ D →
              r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1 - ε) * φb (toUV n (t,v))) ∧
            (∀ p ∈ D, 0 < partialV D r p) ∧
            IsDoubleNullSolution 3 Λ T L R Φ ∧
            (∀ p ∈ S, R (p.1,power p.2) = r p ∧ Φ (p.1,power p.2) = φ p ∧
              L (p.1,power p.2) = 2 * m * |power p.2| ^ (2 * m - 1) * Ω p) ∧
            (∀ q ∈ T, 0 < R q ∧ 0 < partialV T R q) ∧
            (∀ p ∈ S,
              let γ := lapseGamma D Ω r
              |γ p - gammaA d Λ p| ≤
                |p.1| ^ ((2 - alphaC d) / 2) * (|p.2| ^ (d ^ 2) * |p.1| ^ (-d ^ 2) + |p.1| ^ 2)⁻¹ ∧
              |partialV D r p - dvRA d Λ p| ≤
                |p.1| ^ ((2 - alphaC d) / 2) * (1 + |p.1| ^ (d ^ 2 + 2) * |p.2| ^ (-d ^ 2)) ∧
              C⁻¹ * (|p.2| ^ (d ^ 2) * |p.1| ^ (-d ^ 2) + |p.1| ^ 2)⁻¹ ≤ γ p ∧
              γ p ≤ C * (|p.2| ^ (d ^ 2) * |p.1| ^ (-d ^ 2) + |p.1| ^ 2)⁻¹ ∧
              C⁻¹ * (1 + |p.1| ^ (d ^ 2 + 2) * |p.2| ^ (-d ^ 2)) ≤ partialV D r p ∧
              partialV D r p ≤ C * (1 + |p.1| ^ (d ^ 2 + 2) * |p.2| ^ (-d ^ 2)) ∧
              |r p - -p.1 / 2| ≤ C * |p.1| ^ (d ^ 2 + 2) ∧
              |partialU D r p + 1 / 2| ≤ C * |p.1| ^ 2) ∧
            (∀ q ∈ T,
              let γ := lapseGamma T L R
              let lΩ := fun z => Real.log (L z)
              C⁻¹ * |q.1| ≤ R q ∧ R q ≤ C * |q.1| ∧
              C⁻¹ * (|q.1| ^ 2 + |q.2| ^ (2 * m - 1) * |q.1| ^ (-d ^ 2))⁻¹ ≤ γ q ∧
              γ q ≤ C * (|q.1| ^ 2 + |q.2| ^ (2 * m - 1) * |q.1| ^ (-d ^ 2))⁻¹ ∧
              C⁻¹ * (|q.1| ^ (d ^ 2 + 2) + |q.2| ^ (2 * m - 1)) ≤ partialV T R q ∧
              partialV T R q ≤ C * (|q.1| ^ (d ^ 2 + 2) + |q.2| ^ (2 * m - 1)) ∧
              C⁻¹ * |q.1| ^ (d ^ 2) ≤ L q ∧ L q ≤ C * |q.1| ^ (d ^ 2) ∧
              |partialU T Φ q - (d / |q.1|)| ≤ C * |q.1| ^ (1 - alphaC d) ∧
              |partialV T Φ q| ≤
                C * (|q.2| ^ (m - 1) * |q.1| ^ (-(1 / 2) : ℝ) + |q.1| ^ (d ^ 2 + 1)) ∧
              |partialU T (partialV T Φ) q| ≤
                C * (|q.2| ^ (m - 1) * |q.1| ^ (-(3 / 2) : ℝ) + |q.1| ^ (d ^ 2)) ∧
              |partialU T lΩ q| ≤ C * |q.1| ^ (-1 : ℝ) ∧
              |partialU T (partialU T R) q| ≤ C * |q.1|) ∧
            (∀ p ∈ S,
              |lapseGammaBar D r p| ≤ C ∧ |partialU D φ p| ≤ C * |p.1| ^ (-1 : ℝ)) ∧
            (∀ v, (uIn,v) ∈ S →
              |φ (uIn,v)| ≤ C_in ∧ |bondiDr1 D r φ (uIn,v)| ≤ C_in ∧
              |bondiDr2 D r φ (uIn,v)| ≤ C_in ∧ |bondiDr3 D r φ (uIn,v)| ≤ C_in) ∧
            (∀ Ωbg rbg φbg,
              regionI c Λ uIn ∪ CriticalCollapse.regionII c Λ uIn = b0D uIn →
              EqOn rbg (rb ∘ toUV n) (b0D uIn) →
              IsDoubleNullSolution 3 Λ (b0D uIn) Ωbg rbg φbg →
              (∀ p ∈ b0D uIn, 0 < partialV (b0D uIn) rbg p) →
              FirstStripFrozenHigherBounds c Λ uIn ε C T rbg L R Φ) := by
  obtain ⟨C₂₃, hC₂₃, Cγ, hCγ, Cd, hCd, Cr, hCr, Cu, hCu, lo, hlo, hi, hhi, C₁, hC₁, B, hB, _, _,
    η₀, hη₀, hExist⟩ := hExist n hn Λ hΛ
  obtain ⟨Ur,hUr,_,hRadius⟩ := rr64B1_pointwiseRadiusComparisons hCr.le hCu.le
  let K := 1 + Cγ + Cd + 2 * hi * (Cγ + Cd)
  have hK : 1 ≤ K := by
    dsimp [K]
    linarith only [hCγ, hCd, mul_nonneg (show 0 ≤ 2 * hi by positivity) (add_nonneg hCγ.le hCd.le)]
  have hβ₀ : 0 < 2 - alphaC (b0c n) := by
    have hs := (b0Par_c_sq_mem n hn).1.2
    unfold alphaC
    nlinarith only [mul_pos (sub_pos.mpr hs) (by positivity : 0 < b0c n ^ 2 + 2)]
  obtain ⟨Ua,hUa,_,hCut⟩ := firstStrip_approximationCutoff hβ₀ hK
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨eN,heN,_,hIndex⟩ := firstStrip_perturbedIndexWindow (n : ℝ) hnR
  let Chigh := 2 * B + C₂₃ * (2 : ℝ) ^ (2 * (n : ℝ))
  have hChigh : 0 ≤ Chigh := by dsimp [Chigh]; positivity
  let C := 4 + Cr + Cu + lo⁻¹ + hi + C₁ + C₂₃ + (2 * (n : ℝ)) / lo + Chigh
  have hextra : 0 ≤ (2 * (n : ℝ)) / lo := by positivity
  have hCphys : (2 * (n : ℝ)) / lo ≤ C := by
    dsimp [C]
    linarith only [hCr, hCu, inv_pos.mpr hlo, hhi, hC₁, hC₂₃, hChigh]
  have hCinvPhys : C⁻¹ ≤ lo / (2 * (n : ℝ)) := by
    simpa only [inv_div] using inv_anti₀ (by positivity : 0 < (2 * (n : ℝ)) / lo) hCphys
  have hC : 0 < C := by dsimp [C]; positivity
  have hClo : lo⁻¹ ≤ C := by
    dsimp [C]
    linarith only [hCr, hCu, hhi, hC₁, hC₂₃, hextra, hChigh]
  have hCinv : C⁻¹ ≤ lo := by simpa using (inv_anti₀ (inv_pos.mpr hlo) hClo)
  have hChi : hi ≤ C := by
    dsimp [C]
    linarith only [hCr, hCu, inv_pos.mpr hlo, hC₁, hC₂₃, hextra, hChigh]
  have hC₁C : C₁ ≤ C := by
    dsimp [C]
    linarith only [hCr, hCu, inv_pos.mpr hlo, hhi, hC₂₃, hextra, hChigh]
  obtain ⟨_, _, UE₀, hUE₀, eE₀, heE₀, _, hExist⟩ :=
    hExist (η₀ / 2) ⟨half_pos hη₀, (half_lt_self hη₀).le⟩
  let ηSides : ℝ := (6 * (n : ℝ) - 1) / (320 * (n : ℝ)^2)
  have hnPos : (0 : ℝ) < n := by linarith
  have hNum : 0 < 6 * (n : ℝ) - 1 := by linarith
  have hηSides : ηSides ∈ Ioc (0 : ℝ) ((6 * (n : ℝ) - 1) / (160 * (n : ℝ)^2)) := by
    refine ⟨div_pos hNum (by positivity), div_le_div_of_nonneg_left hNum.le (by positivity) ?_⟩
    nlinarith [sq_nonneg (n : ℝ)]
  let hB1 := rr64B1_constructedSourceContract hn hΛ 0 le_rfl
  let hSides := (FrontierSIDES.rr64b2Sides_source hn hΛ).choose_spec.2 ηSides hηSides
  let UE := min UE₀ (min hB1.choose hSides.choose)
  let eE := min eE₀ (min (min hB1.choose_spec.2.choose hSides.choose_spec.2.choose) (1 / 3184))
  have hUE : 0 < UE := lt_min hUE₀ (lt_min hB1.choose_spec.1 hSides.choose_spec.1)
  have heE : 0 < eE := lt_min heE₀ (lt_min
    (lt_min hB1.choose_spec.2.choose_spec.1 hSides.choose_spec.2.choose_spec.1) (by norm_num))
  obtain ⟨UG,hUG,_,eG,heG,heGcap,hGeometry⟩ :=
    MiscBGB.bgStrip_curve_inclusion hn (b0Par_c_sq n hn) hΛ
  let U := min (min UE UG) (min (min (1 / 2) Ur) Ua)
  let e := min (min eE eG) eN
  refine ⟨U, lt_min (lt_min hUE hUG) (lt_min (lt_min (by norm_num) hUr) hUa),
    e, lt_min (lt_min heE heG) heN, C, hC, ?_⟩
  intro uIn hu
  have huE : uIn ∈ Ico (-UE) 0 :=
    ⟨(neg_le_neg ((min_le_left _ _).trans (min_le_left _ _))).trans hu.1,hu.2⟩
  obtain ⟨C_in, hC_in, hConeExist⟩ := hExist uIn huE
  refine ⟨C_in,hC_in,?_⟩
  intro V₀ hV₀ Ωb rb φb hBackground hCenter ε hε c t d m I S D power T
  have huG : |uIn| ≤ UG := by
    rw [abs_of_neg hu.2]
    exact (neg_le.mp hu.1).trans ((min_le_left _ _).trans (min_le_right _ _))
  have huSmall : -1 < uIn :=
    (by norm_num : (-1:ℝ) < -(1/2)).trans_le
      ((neg_le_neg ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))).trans hu.1)
  have hεE : ε ∈ Ioo 0 (min eE (eps1 uIn)) :=
    ⟨hε.1, hε.2.trans_le (min_le_min ((min_le_left _ _).trans (min_le_left _ _)) le_rfl)⟩
  have hεG : ε ≤ eG := (hε.2.trans_le (min_le_left _ _)).le.trans ((min_le_left _ _).trans (min_le_right eE eG))
  have hε1 : ε < 1 := (hεG.trans heGcap).trans_lt (by norm_num)
  obtain ⟨huT, ht⟩ := (bn01_between_iff hu.2 huSmall hε.1).2
    (hε.2.trans_le (min_le_right _ _))
  have hd : 0 < d := mul_pos (sub_pos.mpr hε1) (b0Par_c_pos n hn)
  let X := vCurve d Λ t
  have hXEq : vCurveEps c Λ ε (uEps ε) = X :=
    congrFun (Eps290.vCurveEps_eq_vCurve c Λ ε) _
  have hX : X < 0 := by
    rw [← hXEq]
    exact vCurveEps_neg c Λ ε _ hΛ hd.ne' ht
  have hIEq : I = regionIEps uIn (uEps ε) c Λ ε := by
    ext p
    simp only [I, regionIEpsSet, regionIEps, mem_ofPred_eq, uEpsVal, uEps,
      Eps290.vCurveEps_eq_vCurve, cEps]
  have hSEq : S = RrChainC.firstStrip c Λ uIn ε := firstStrip_frozenCarrier c Λ uIn ε hX
  have hCurve (u : ℝ) (h : u ∈ Icc uIn t) : u ≤ vCurve d Λ u := by
    have hMem := hGeometry ε uIn u hε.1 hεG huG h
    simpa only [Eps290.vCurveEps_eq_vCurve, cEps, d, c] using hMem.2.2.1
  obtain ⟨hD, hTerminal, hCenters⟩ :=
    firstStrip_frozenMixedDomain hΛ (b0Par_c_pos n hn) ⟨hε.1,hε1⟩ hCurve
  obtain ⟨_, _, ηM, XL, ΩM, rM, φM, _, dev, _, hUI, hID, hCI, hTrace, hK, hSD,
    _, hSolS, hChartSol, hRelative, hRadiusChart, hC₀, hFirst, source, z, hz, hSourceDomain, hSourceI, _,
    hSourceRadius, _, hCorrected⟩ := hConeExist V₀ hV₀ Ωb rb φb hBackground hCenter ε hεE
  have hK' : kM uIn t (vCurveEps c Λ ε (uEps ε)) ⊆ dev.domain := hK
  have hDom' : I ∪ S = kM uIn t (vCurveEps c Λ ε (uEps ε)) := hD.trans (congrArg (kM uIn t) hXEq.symm)
  obtain ⟨hDEq, hSol, hCenterD⟩ := firstStrip_frozenPhysicalData dev hK' hDom'
    (hIEq.symm ▸ hUI) (hIEq.symm ▸ hCI) hCenters
  have hCone (v : ℝ) (hv : v ∈ Icc t (vCurveEps c Λ ε (uEps ε))) : (t,v) ∈ D := by
    change (t,v) ∈ I ∪ S
    rw [hDom']
    exact ⟨huT.le,le_rfl,hv.1,hv.2⟩
  have hSlopeTerminal := firstStrip_terminalSlope_of_source source hSol hCone
    (fun v hv => hSourceRadius (by
      rw [← hIEq]
      exact hTerminal v (hCone v hv)))
  have hSlope : ∀ p ∈ D, 0 < partialV D dev.radius p := by
    change ∀ p ∈ I ∪ S, 0 < partialV (I ∪ S) dev.radius p
    change ∀ v ∈ Icc t (vCurveEps c Λ ε (uEps ε)),
      0 < partialV (I ∪ S) dev.radius (t,v) at hSlopeTerminal
    rw [hDom'] at hSol hCenterD hSlopeTerminal ⊢
    exact firstStrip_frozenPhysicalSlope hΛ hSol hCenterD hSlopeTerminal
  have hdle : d ≤ b0c n :=
    mul_le_of_le_one_left (b0Par_c_pos n hn).le (by linarith only [hε.1])
  let b := 1 - d ^ 2
  have hb : 0 < b := by
    have hdSq := pow_le_pow_left₀ hd.le hdle 2
    exact sub_pos.mpr (hdSq.trans_lt (b0Par_c_sq_mem n hn).1.2)
  have hm : 0 < m := one_div_pos.mpr (mul_pos (by norm_num) hb)
  have hbm : 1 / (2 * m) = b := by dsimp only [m, b]; field_simp
  have hmr : b⁻¹ = 2 * m := by
    change b⁻¹ = 2 * (1 / (2 * b))
    field_simp
  have hpEq (v : ℝ) (hv : v < 0) : power v = negativePowerChart b v := by
    change -|v| ^ (1 / (2 * m)) = -(-v) ^ b
    rw [hbm, abs_of_neg hv]
  have hSneg (p : ℝ × ℝ) (hp : p ∈ S) : p.2 < 0 := hp.2.2.2.trans_lt hX
  let w := fun p : ℝ × ℝ => (p.1,negativePowerChart b⁻¹ p.2)
  let L := fun q => dev.lapse (w q) / (b * (-(w q).2) ^ (b - 1))
  let R := dev.radius ∘ w
  let Φ := dev.scalar ∘ w
  have hT : T = (fun p : ℝ × ℝ => (p.1, negativePowerChart b p.2)) ''
      RrChainC.firstStrip c Λ uIn ε := by
    change (fun p : ℝ × ℝ => (p.1, power p.2)) '' S = _
    rw [← hSEq]
    exact EqOn.image_eq (fun p hp => Prod.ext rfl (hpEq p.2 (hSneg p hp)))
  have hNegS : ∀ p ∈ RrChainC.firstStrip c Λ uIn ε, p.2 < 0 :=
    fun p hp => hSneg p (hSEq.symm ▸ hp)
  have hSubS : RrChainC.firstStrip c Λ uIn ε ⊆ D := fun p hp => Or.inr (hSEq.symm ▸ hp)
  have hNMem : ε ∈ Icc (0 : ℝ) eN :=
    ⟨hε.1.le,(hε.2.trans_le (min_le_left _ _)).le.trans (min_le_right _ _)⟩
  obtain ⟨_, _, hmLow, hmHigh, _⟩ := hIndex c (b0Par_c_sq n hn) ε hNMem
  have hm₁ : 1 ≤ 2 * m := by change (n : ℝ) - 0.02 ≤ m at hmLow; linarith only [hnR, hmLow]
  have haJac : 1 / (2 * m) * (2 * m - 1) = d ^ 2 := by
    rw [hbm]
    have hh : b * (2 * m) = 1 := by rw [← hmr, mul_inv_cancel₀ hb.ne']
    dsimp only [b] at hh ⊢
    nlinarith only [hh]
  have hSolT : IsDoubleNullSolution 3 Λ T L R Φ := hT.symm ▸ hChartSol
  refine ⟨dev.lapse,dev.radius,dev.scalar,L,R,Φ,huT,hSol,hCenterD,?_,hSlope,hSolT,?_,?_,?_,?_,?_,?_,?_⟩
  · intro v hv
    exact hTrace v (hIEq ▸ hTerminal v hv)
  · intro p hp
    exact firstStrip_powerFieldReadings hb hmr (hSneg p hp) (hpEq _ (hSneg p hp))
      dev.lapse dev.radius dev.scalar
  · intro q hq
    have hq' := hT ▸ hq
    obtain ⟨p,hp,rfl⟩ := hq
    have hR : R (p.1,power p.2) = dev.radius p := by
      rw [hpEq _ (hSneg p hp)]
      exact (hRadiusChart p (hSEq ▸ hp)).1
    rw [hR]
    have hpNeg : p.1 < 0 := hp.2.1.trans_lt ht
    have hAbs : |p.1| ≤ Ur := by
      rw [abs_of_neg hpNeg]
      exact (neg_le.mp (hu.1.trans hp.1)).trans
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    obtain ⟨_, _, _, _, hr, huR⟩ := hRelative p (hSEq ▸ hp)
    have hPos := (hRadius (abs_pos.mpr hpNeg.ne) hAbs (sq_nonneg d) hr huR).1
    refine ⟨(div_pos (abs_pos.mpr hpNeg.ne) (by norm_num)).trans_le hPos,?_⟩
    rw [hT]
    have hRow := (hC₀ (p.1,power p.2) hq').2.1
    have hW : power p.2 < 0 :=
      neg_lt_zero.mpr (Real.rpow_pos_of_pos (abs_pos.mpr (hSneg p hp).ne) _)
    exact (mul_pos hlo (add_pos_of_nonneg_of_pos
      (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr hW.ne) _))).trans_le hRow.1

  · intro p hp γ
    have hpS := hSEq ▸ hp
    have hpD := hSubS hpS
    have hpv := hSneg p hp
    have hpu : p.1 < 0 := hp.2.1.trans_lt ht
    have hx : 0 < |p.1| := abs_pos.mpr hpu.ne
    have hxU : |p.1| ≤ Ua := by
      rw [abs_of_neg hpu]
      exact (neg_le.mp (hu.1.trans hp.1)).trans ((min_le_right _ _).trans (min_le_right _ _))
    have haLe : d ^ 2 ≤ (b0c n) ^ 2 := pow_le_pow_left₀ hd.le hdle 2
    have hβ : 2 - alphaC (b0c n) ≤ 2 - alphaC d := by
      unfold alphaC
      exact sub_le_sub_left (mul_le_mul haLe
        (show d ^ 2 + 1 ≤ (b0c n) ^ 2 + 1 by linarith only [haLe])
        (by positivity) (sq_nonneg _)) 2
    obtain ⟨hcut₁,hcut₂⟩ := hCut |p.1| ⟨hx,hxU⟩ (2 - alphaC d) hβ
    obtain ⟨_, _, hγrel, ⟨err,herr,herrEq⟩, hr, hru⟩ := hRelative p hpS
    have hρ := hSol.2.2.2.1.differentiableOn (by norm_num) _ hpD
    have hVRestrict := Model2.partialV_subset hSubS hSolS.2.1 hpS hρ
    have hq := mem_image_of_mem (fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)) hpS
    obtain ⟨hγB,hsB,_⟩ := hC₀ _ hq
    rw [← hpEq _ hpv] at hγB hsB
    have hTransport := EpsChainB.negativePowerChart_partials hb hNegS hSolS.2.1 hpS
      (hSolS.2.2.2.1.differentiableOn (by norm_num) _ hpS)
    rw [← hpEq _ hpv, hVRestrict] at hTransport
    have hJacEq : (b * (-p.2) ^ (b - 1))⁻¹ = 2 * m * |p.2| ^ (d ^ 2) := by
      rw [mul_inv_rev, ← Real.rpow_neg (neg_pos.mpr hpv).le, hmr, abs_of_neg hpv,
        show -(b - 1) = d ^ 2 by dsimp [b]; ring, mul_comm]
    rw [hJacEq] at hTransport
    have hGamma := (EpsChainB.solution_bondiFields_powerChart hb hNegS hSolS p hpS).1
    rw [← hpEq _ hpv] at hGamma
    change _ = dev.lapse p / partialV (RrChainC.firstStrip c Λ uIn ε) dev.radius p at hGamma
    rw [hVRestrict] at hGamma
    change L (p.1,power p.2) / partialV
      ((fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)) '' RrChainC.firstStrip c Λ uIn ε) R
        (p.1,power p.2) = γ p at hGamma
    let Tpower := (fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)) '' RrChainC.firstStrip c Λ uIn ε
    let q := (p.1, power p.2)
    let W := (|q.2| ^ (2 * m - 1) * |q.1| ^ (-d ^ 2) + |q.1| ^ (2 : ℝ))⁻¹
    let Y := |q.1| ^ (d ^ 2 + 2) + |q.2| ^ (2 * m - 1)
    change lo * W ≤ L q / partialV Tpower R q ∧ L q / partialV Tpower R q ≤ hi * W at hγB
    change lo * Y ≤ partialV Tpower R q ∧ partialV Tpower R q ≤ hi * Y at hsB
    have hDv : partialV Tpower R q = (2 * m * |p.2| ^ (d ^ 2)) * partialV D dev.radius p :=
      hTransport.2
    change L q / partialV Tpower R q = γ p at hGamma
    rw [hGamma] at hγB
    dsimp only [W] at hγB
    rw [Real.rpow_two, add_comm _ (|q.1| ^ 2)] at hγB
    rw [hDv] at hsB
    obtain ⟨hγlo,hγhi,hslo,hshi⟩ := firstStrip_physicalComparisons hlo hhi hx hpv hm hm₁ hmHigh
      haJac hγB.1 hγB.2 hsB.1 hsB.2
    have hγpos : 0 < γ p := div_pos (hSol.2.2.2.2.2.1 _ hpD) (hSlope p hpD)
    rw [hDEq] at hγrel herrEq hru
    change partialV D dev.radius p = dvRA d Λ p * (1 + err) at herrEq
    have hErr : |partialV D dev.radius p / dvRA d Λ p - 1| ≤ Cd * |p.1| ^ (2 - alphaC d) := by
      have hne : dvRA d Λ p ≠ 0 := by
        intro hz
        rw [hz, zero_mul] at herrEq
        exact (hSlope p hpD).ne' herrEq
      have heq : partialV D dev.radius p / dvRA d Λ p - 1 = err := by
        rw [herrEq]
        field_simp
        ring
      rwa [heq]
    let wγ := (|p.2| ^ (d ^ 2) * |p.1| ^ (-d ^ 2) + |p.1| ^ 2)⁻¹
    let ws := 1 + |p.1| ^ (d ^ 2 + 2) * |p.2| ^ (-d ^ 2)
    have hwγ : 0 ≤ wγ := by dsimp [wγ]; positivity
    have hws : 0 ≤ ws := by dsimp [ws]; positivity
    have hCγK : Cγ ≤ K := by
      dsimp [K]
      linarith only [hCd, mul_nonneg (show 0 ≤ 2 * hi by positivity) (add_nonneg hCγ.le hCd.le)]
    have hCdK : Cd ≤ K := by
      dsimp [K]
      linarith only [hCγ, mul_nonneg (show 0 ≤ 2 * hi by positivity) (add_nonneg hCγ.le hCd.le)]
    have hγclose := firstStrip_relative_to_absolute hγpos
      ((mul_le_mul_of_nonneg_right hCγK (Real.rpow_nonneg hx.le _)).trans hcut₂) hγhi hγrel
    have hsclose := firstStrip_relative_to_absolute (hSlope p hpD)
      ((mul_le_mul_of_nonneg_right hCdK (Real.rpow_nonneg hx.le _)).trans hcut₂) hshi hErr
    have hAbs (k w : ℝ) (hkw : 2 * hi * k ≤ K) (hw : 0 ≤ w) :
        2 * (hi * w) * (k * |p.1| ^ (2 - alphaC d)) ≤
          |p.1| ^ ((2 - alphaC d) / 2) * w := by
      calc
        _ = ((2 * hi * k) * |p.1| ^ (2 - alphaC d)) * w := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right hkw (Real.rpow_nonneg hx.le _)).trans hcut₁) hw
    have hCrC : Cr ≤ C := by
      dsimp [C]
      linarith only [hCu, inv_pos.mpr hlo, hhi, hC₁, hC₂₃, hextra, hChigh]
    have hCuC : Cu ≤ C := by
      dsimp [C]
      linarith only [hCr, inv_pos.mpr hlo, hhi, hC₁, hC₂₃, hextra, hChigh]
    refine ⟨hγclose.trans (hAbs Cγ wγ ?_ hwγ), hsclose.trans (hAbs Cd ws ?_ hws),
      (mul_le_mul_of_nonneg_right hCinv hwγ).trans hγlo,
      hγhi.trans (mul_le_mul_of_nonneg_right hChi hwγ),
      (mul_le_mul_of_nonneg_right hCinvPhys hws).trans hslo,
      hshi.trans (mul_le_mul_of_nonneg_right hChi hws), ?_, ?_⟩
    · dsimp [K]
      nlinarith only [hCγ,hCd,mul_nonneg (show 0 ≤ 2 * hi by positivity) hCd.le]
    · dsimp [K]
      nlinarith only [hCγ,hCd,mul_nonneg (show 0 ≤ 2 * hi by positivity) hCγ.le]
    · rw [← abs_of_neg hpu]
      exact hr.trans (mul_le_mul_of_nonneg_right hCrC (Real.rpow_nonneg hx.le _))
    · exact hru.trans (mul_le_mul_of_nonneg_right hCuC (sq_nonneg _))
  · intro q hq
    have hq' := hT ▸ hq
    obtain ⟨hγ, hrv, hΩ⟩ := hC₀ q hq'
    obtain ⟨hφu, hφv, hφuv, hΩu, hruu⟩ := hFirst q hq'
    have hqr : ∃ p ∈ S, q = (p.1, power p.2) := by
      obtain ⟨p, hp, rfl⟩ := hq
      exact ⟨p, hp, rfl⟩
    obtain ⟨p, hp, hqp⟩ := hqr
    have hpn := hp.2.1.trans_lt ht
    have hpr := (hRadiusChart p (hSEq ▸ hp)).1
    change R (p.1,negativePowerChart b p.2) = dev.radius p at hpr
    rw [← hpEq _ (hSneg p hp), ← hqp] at hpr
    obtain ⟨_, _, _, _, hr, hRu⟩ := hRelative p (hSEq ▸ hp)
    have hqabs : |q.1| ≤ Ur := by
      rw [hqp, abs_of_neg hpn]
      exact (neg_le.mp (hu.1.trans hp.1)).trans
        ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
    have hqn : 0 < |q.1| := by rw [hqp]; exact abs_pos.mpr hpn.ne
    have hpr' : |R q - |q.1| / 2| ≤ Cr * |q.1| ^ (d ^ 2 + 2) := by
      rw [hpr, hqp]
      exact hr
    have hpu' : |partialU dev.domain dev.radius p + 1 / 2| ≤ Cu * |q.1| ^ 2 := by
      rw [hqp]
      exact hRu
    obtain ⟨hrlo, hrhi, _⟩ := hRadius hqn hqabs (sq_nonneg d) hpr' hpu'
    have h4C : (4 : ℝ) ≤ C := by
      dsimp [C]
      linarith only [hCr, hCu, inv_pos.mpr hlo, hhi, hC₁, hC₂₃, hextra, hChigh]
    have hC4 := inv_anti₀ (by norm_num : (0:ℝ) < 4) h4C
    have hRadLo : C⁻¹ * |q.1| ≤ R q :=
      (mul_le_mul_of_nonneg_right hC4 (abs_nonneg _)).trans (by simpa [div_eq_mul_inv, mul_comm] using hrlo)
    have hRadHi : R q ≤ C * |q.1| :=
      hrhi.trans (le_mul_of_one_le_left (abs_nonneg _) (by linarith only [h4C]))
    rw [hT]
    simp only [Real.rpow_two] at hγ
    rw [add_comm _ (|q.1| ^ 2)] at hγ
    refine ⟨hRadLo, hRadHi, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right hCinv (by positivity)).trans hγ.1
    · exact hγ.2.trans (mul_le_mul_of_nonneg_right hChi (by positivity))
    · exact (mul_le_mul_of_nonneg_right hCinv (by positivity)).trans hrv.1
    · exact hrv.2.trans (mul_le_mul_of_nonneg_right hChi (by positivity))
    · exact (mul_le_mul_of_nonneg_right hCinv (by positivity)).trans hΩ.1
    · exact hΩ.2.trans (mul_le_mul_of_nonneg_right hChi (by positivity))
    · exact hφu.trans (mul_le_mul_of_nonneg_right hC₁C (by positivity))
    · exact hφv.trans (mul_le_mul_of_nonneg_right hC₁C (by positivity))
    · exact hφuv.trans (mul_le_mul_of_nonneg_right hC₁C (by positivity))
    · exact hΩu.trans (mul_le_mul_of_nonneg_right hC₁C (by positivity))
    · exact hruu.trans (mul_le_mul_of_nonneg_right hC₁C (by positivity))
  · intro p hp
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hBondi, _, _, _, _, _⟩ := hCorrected
    have hpS := hSEq ▸ hp
    let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let Tpower := F '' RrChainC.firstStrip c Λ uIn ε
    have hq := mem_image_of_mem F hpS
    obtain ⟨_,hBar,hU⟩ := hBondi _ hq
    obtain ⟨eBar,eU,_⟩ := firstStrip_physicalBondiTransport hb hNegS hSubS hSolS hSol hSlope p hpS
    change |Gt36.bondiGammabar Tpower R (F p)| ≤ C₂₃ at hBar
    change |partialU Tpower Φ (F p)| ≤ C₂₃ * |p.1| ^ (-1 : ℝ) at hU
    change Gt36.bondiGammabar Tpower R (F p) = _ at eBar
    change partialU Tpower Φ (F p) = _ at eU
    have hCe : C₂₃ ≤ C := by
      dsimp [C]
      linarith only [hCr, hCu, inv_pos.mpr hlo, hhi, hC₁, hextra, hChigh]
    rw [eBar] at hBar
    rw [eU] at hU
    exact ⟨hBar.trans hCe, hU.trans (mul_le_mul_of_nonneg_right hCe (by positivity))⟩
  · intro v hv
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hIncoming, _, _⟩ := hCorrected
    have hpS := hSEq ▸ hv
    let F := fun p : ℝ × ℝ => (p.1,negativePowerChart b p.2)
    let Tpower := F '' RrChainC.firstStrip c Λ uIn ε
    have hq := mem_image_of_mem F hpS
    obtain ⟨_,_,hRadial⟩ := firstStrip_physicalBondiTransport hb hNegS hSubS hSolS hSol hSlope
      (uIn,v) hpS
    have hRead (j : ℕ) (hj : j ≤ 3) : |((radialOperator Tpower R)^[j]) Φ (F (uIn,v))| ≤ C_in :=
      hIncoming _ hq rfl j hj
    have hOp (A : Set (ℝ × ℝ)) (r : ℝ × ℝ → ℝ) :
        radialOperator A r = BdBondi.radial A r := by
      funext f p
      simp [radialOperator, BdBondi.radial, div_eq_mul_inv, mul_comm]
    have hBound (j : ℕ) (hj : j ≤ 3) : |((BdBondi.radial D dev.radius)^[j]) dev.scalar (uIn,v)| ≤ C_in := by
      have hp := hRadial j hj
      change ((BdBondi.radial Tpower R)^[j]) Φ (F (uIn,v)) = _ at hp
      rw [← hp]
      simpa only [hOp] using hRead j hj
    change _ ∧ _ ∧ _ ∧ _
    exact ⟨hBound 0 (by decide),hBound 1 (by decide),hBound 2 (by decide),hBound 3 (by decide)⟩

  · intro Ωbg rbg φbg hFull hPull hBgPhysical hBgSlope
    let VEnd := firstStripPowerV c ε (epsilonSeam c Λ ε)
    let σ := firstStripPowerV c ε t
    let J := Icc z VEnd
    let H₀ := hHatFn c Λ uIn ε rbg
    let A := fun v => ε * (2 - ε) * Real.log (2 * partialV source.domain source.radius (t,v))
    let H := fun W => if σ < W then A (outgoingPowerInverse m W)
      else A (outgoingPowerInverse m σ)
    let χ := renormalizedV H VEnd
    let F := fun p : ℝ × ℝ => (p.1, negativePowerChart b p.2)
    let G := fun q : ℝ × ℝ => (q.1, χ q.2)
    let Kp := (curveCoeffEps c Λ ε)^b
    let β := 2 - alphaC d
    let uC := fun W : ℝ => -(|W|/Kp)^(1/β)
    obtain ⟨hH, hJ, _, _, hSmall, hLow, _, hRows, _, hMixed, _, _, _, _, _, _, _, _, _⟩ :=
      hCorrected
    change ContDiffOn ℝ 1 H J at hH
    change MapsTo Prod.snd (F '' RrChainC.firstStrip c Λ uIn ε) J at hJ
    rw [← hT] at hJ
    have hPowerEq {v : ℝ} (hv : v < 0) :
        firstStripPowerV c ε v = negativePowerChart b v := hpEq _ hv
    have hTop := source.hab
    change t < epsilonSeam c Λ ε at hTop
    have hEnd : epsilonSeam c Λ ε < 0 := by
      change vCurveEps c Λ ε (uEps ε) < 0
      rw [hXEq]
      exact hX
    have ht' : t < 0 := ht
    have hVendNeg : VEnd < 0 := by
      change firstStripPowerV c ε (epsilonSeam c Λ ε) < 0
      rw [hPowerEq hEnd]
      exact neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr hEnd) _)
    have hσV : σ < VEnd := by
      change firstStripPowerV c ε t < firstStripPowerV c ε (epsilonSeam c Λ ε)
      rw [hPowerEq ht',hPowerEq hEnd]
      exact (negativePowerChart_diffeomorphism hb 1).strictMonoOn ht hEnd hTop
    have hzV := hz.trans hσV
    have hσJ : σ ∈ J := ⟨hz.le,hσV.le⟩
    have hTraceSrc := firstStrip_terminalSourceRadius_eq (r := dev.radius)
      (rb := rb ∘ toUV n) source hSourceI hSourceRadius (fun v hv => (hTrace v hv).1)
    have hEq : EqOn H₀ H J := by
      intro W hW
      have hh := firstStrip_frozenAnomaly_eq hn hΛ hV₀ ⟨hε.1,hε1⟩ huT.le
        hBackground hCenter hFull hPull source hSourceDomain hTraceSrc W hW.2
      change H₀ W = A (outgoingPowerInverse m (if σ < W then W else σ)) at hh
      rw [hh]
      by_cases h : σ < W <;> simp [H,h]
    have hSmooth (W : ℝ) (hW : W < 0) (hWσ : W ≠ σ) : ContDiffAt ℝ 3 H₀ W :=
      firstStrip_frozenAnomaly_smooth_off_seam hFull hBgPhysical hBgSlope huT.le hm hW hWσ
    have hNegT : MapsTo Prod.snd T (Iio 0) := by
      rintro _ ⟨p,hp,rfl⟩
      exact neg_neg_of_pos (Real.rpow_pos_of_pos (abs_pos.mpr (hSneg p hp).ne) _)
    have hm3 : 3 ≤ m := by
      change (n : ℝ) - 0.02 ≤ m at hmLow
      linarith only [hnR,hmLow]
    have hJsmall : ∀ W ∈ J, |H W| ≤ Real.log 2 := fun W hW => (hSmall W hW).1
    have hKp : 0 < Kp := by
      have hK0 : 0 < curveCoeffEps c Λ ε := by
        unfold curveCoeffEps
        exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
      exact Real.rpow_pos_of_pos hK0 _
    have hβ : 0 < β := by
      change 0 < 2 - alphaC d
      unfold alphaC
      nlinarith only [mul_pos hb (show 0 < d^2 + 2 by positivity)]
    let VCurve := fun x : ℝ => -(Kp*|x|^β)
    have hCurveChart (x : ℝ) : negativePowerChart b (vCurveEps c Λ ε x) = VCurve x :=
      firstStripPower_matchingCurve hΛ hd.ne' x
    let Tpow := {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ VCurve q.1 ≤ q.2 ∧ q.2 ≤ VCurve t}
    have hTpow : T = Tpow := hT.trans (firstStripPower_eq_realFirstStrip hΛ hd.ne' (sub_pos.mp hb) ht)
    have hPowerInverse (v : ℝ) (hv : v < 0) :
        outgoingPowerInverse m (firstStripPowerV c ε v) = v := rrF1ChDef_powerInverse_left hm hv
    have hMatching (q : ℝ × ℝ) (hq : q ∈ T) :
        (uC q.2,q.2) ∈ T ∧ uC q.2 = uCurve d Λ (-|q.2|^(2*m)) :=
      firstStrip_powerMatchingPoint ht hΛ hd hKp hβ rfl (fun _ => hPowerEq) hCurveChart
        hNegT hTpow hPowerInverse q hq
    have hPosL : ∀ q ∈ T, 0 < L q := hSolT.2.2.2.2.2.1
    have hCfirst : 2 * B ≤ C := by
      dsimp [C,Chigh]
      linarith only [hCr, hCu, inv_pos.mpr hlo, hhi, hC₁, hC₂₃, hextra,
        mul_nonneg hC₂₃.le (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) (2 * (n : ℝ)))]
    have hChigher : C₂₃ * (2 : ℝ) ^ (2 * (n : ℝ)) ≤ C := by
      dsimp [C,Chigh]
      linarith only [hCr, hCu, inv_pos.mpr hlo, hhi, hC₁, hC₂₃, hextra, hB]
    intro q hq hqσ
    change q.2 ≠ σ at hqσ
    have hq' := hT ▸ hq
    obtain ⟨hqc, huc⟩ := hMatching q hq
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hClean⟩ := hLow q hq'
    change |partialV (F '' RrChainC.firstStrip c Λ uIn ε) (fun y => Real.log (L y)) q -
        derivWithin H J q.2| +
      |partialV (F '' RrChainC.firstStrip c Λ uIn ε) (fun y => Real.log (L y)) (uC q.2,q.2) -
        derivWithin H J q.2| ≤ B * (|q.1|^(d^2+1) + |q.2|^(m-1)*|uC q.2|^(-(1/2):ℝ)) at hClean
    rw [← hT] at hClean
    have hFirst := firstStrip_frozenFirstLapseBound hzV hH hSolT.2.1 hJ hEq hJsmall
      (hSolT.2.2.1.differentiableOn (by norm_num)) hPosL hq hqc hClean
    obtain ⟨_, hClosedL,hClosedR,hOpenL,hOpenR⟩ := hRows q hq'
    let left := (G ∘ F) '' (RrChainC.firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Iic t)
    let right := (G ∘ F) '' (RrChainC.firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Ici t)
    let leftOpen := (G ∘ F) '' (RrChainC.firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Iio t)
    let rightOpen := (G ∘ F) '' (RrChainC.firstStrip c Λ uIn ε ∩ Prod.snd ⁻¹' Ioi t)
    have hMo := (negativePowerChart_diffeomorphism hb 1).strictMonoOn
    have eσ : σ = negativePowerChart b t := hPowerEq ht'
    have hlt (x : ℝ × ℝ) (hx : x ∈ RrChainC.firstStrip c Λ uIn ε) :
        x.2 < t ↔ (F x).2 < σ := by
      change _ ↔ negativePowerChart b x.2 < σ
      rw [eσ]
      exact (hMo.lt_iff_lt (hNegS x hx) ht).symm
    have hgt (x : ℝ × ℝ) (hx : x ∈ RrChainC.firstStrip c Λ uIn ε) :
        t < x.2 ↔ σ < (F x).2 := by
      change _ ↔ σ < negativePowerChart b x.2
      rw [eσ]
      exact (hMo.lt_iff_lt ht (hNegS x hx)).symm
    let side := G '' (T ∩ Prod.snd ⁻¹' (if q.2 < σ then Iio σ else Ioi σ))
    let closed := G '' (T ∩ Prod.snd ⁻¹' (if q.2 < σ then Iic σ else Ici σ))
    have hSideChoice : (side = leftOpen ∧ closed = left ∧ G q ∈ leftOpen ∧ G q ∈ left) ∨
        (side = rightOpen ∧ closed = right ∧ G q ∈ rightOpen ∧ G q ∈ right) :=
      firstStrip_chartSide hT hq hqσ hlt hgt
    have hHigher := firstStrip_frozenHigherFromRows (a := d^2) (C := C₂₃)
      (R := R) (Φ := Φ) (L := L) hzV hVendNeg.le hH hEq hJsmall
      hSolT.2.1 hJ hNegT hσJ hSmooth hm3 hmHigh hC₂₃.le
      (hSolT.2.2.2.1.of_le (by norm_num)) hSolT.2.2.2.2.1 hSolT.2.2.1 hPosL hq hqσ (uC q.2)
    have hopenMem : side ∈ ({leftOpen,rightOpen} : Set (Set (ℝ × ℝ))) ∧ G q ∈ side := by
      rcases hSideChoice with ⟨e,_,h,_⟩ | ⟨e,_,h,_⟩
      · rw [e]; exact ⟨mem_insert _ _,h⟩
      · rw [e]; exact ⟨mem_insert_of_mem _ (mem_singleton _),h⟩
    have hRead := hMixed side hopenMem.1 q hq' hopenMem.2
    obtain ⟨er₂, eφ₂, eφu₂, eℓu, eruu, eru₂, _⟩ := hRead
    obtain ⟨⟨r₂, φ₂, φu₂, ℓu, ruu, ru₂, _⟩, _, _, _, _⟩ := hRows q hq'
    let chartRead := fun p : ℝ × ℝ => (p.1, Function.invFunOn χ J p.2)
    let rHat := R ∘ chartRead
    let φHat := Φ ∘ chartRead
    let ellHat := fun p => Real.log (L (chartRead p) * Real.exp (-H (chartRead p).2))
    let x := |q.1|
    let y := |(G q).2|
    let u := |uC q.2|
    let closedRows := fun (s : Set (ℝ × ℝ)) =>
      let v := partialV s
      |v (v ellHat) (G q)| ≤ C₂₃ * (x^(2*d^2+2) + y^(m-2)*u^(-(1/2):ℝ)) ∧
      |v (v (v rHat)) (G q)| ≤
        C₂₃ * (x^(3*d^2+4) + x^(d^2+2)*y^(m-2)*u^(-(1/2):ℝ) + y^(2*m-3)) ∧
      |Real.sqrt (rHat (G q)) * v (v (v φHat)) (G q)| ≤
        C₂₃ * (x^(3*d^2+7/2) + y^(m-3) + y^(m-2)*u^(-(1/2):ℝ)*x^(d^2+3/2))
    let openRows := fun (s : Set (ℝ × ℝ)) =>
      let v := partialV s
      |v (v (v ellHat)) (G q)| ≤
        C₂₃ * (x^(3*d^2+3) + y^(m-2)*u^(-(1/2):ℝ) + y^(m-3)*x^(-(1/2):ℝ)) ∧
      |v (v (v (v rHat))) (G q)| ≤
        C₂₃ * (x^(4*d^2+5) + x^(d^2+2)*y^(m-2)*u^(-(1/2):ℝ) + y^(m-3))
    have hClosed : closedRows closed := by
      rcases hSideChoice with ⟨_, e, _, h⟩ | ⟨_, e, _, h⟩
      · rw [e]; exact hClosedL h
      · rw [e]; exact hClosedR h
    have hOpen : openRows side := by
      rcases hSideChoice with ⟨e, _, h, _⟩ | ⟨e, _, h, _⟩
      · rw [e]; exact hOpenL h
      · rw [e]; exact hOpenR h
    obtain ⟨ℓ₂,r₃,φ₃⟩ := hClosed
    obtain ⟨ℓ₃,r₄⟩ := hOpen
    change _ ≤ C₂₃ * (x^(2*d^2+2) + x^(d^2+1)*y^(m-1)*u^(-(1/2):ℝ)) at ru₂
    rw [mul_assoc, mul_comm (x^(d^2+1))] at ru₂
    have hh := hHigher (firstStrip_absBoundOfEq er₂ r₂) (firstStrip_absBoundOfEq eφ₂ φ₂)
      (firstStrip_absBoundOfEq eφu₂ φu₂) (firstStrip_absBoundOfEq eℓu ℓu) ℓ₂
      (firstStrip_absBoundOfEq eruu ruu) (firstStrip_absBoundOfEq eru₂ ru₂) r₃ φ₃ ℓ₃ r₄
    simp only [huc] at hFirst hh
    obtain ⟨r₂, φ₂, φu₂, ℓu, ℓ₂, ruu, ru₂, r₃, φ₃, ℓ₃, r₄⟩ := hh
    have hC₂₃N : 0 < C₂₃ * (2 : ℝ) ^ (2 * (n : ℝ)) :=
      mul_pos hC₂₃ (Real.rpow_pos_of_pos two_pos _)
    exact ⟨firstStrip_enlargeBound (add_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_pos two_pos hB) hCfirst hFirst,
      firstStrip_enlargeBound (abs_nonneg _) hC₂₃N hChigher r₂,
      firstStrip_enlargeBound (abs_nonneg _) hC₂₃N hChigher φ₂,
      firstStrip_enlargeBound (abs_nonneg _) hC₂₃N hChigher φu₂,
      firstStrip_enlargeBound (abs_nonneg _) hC₂₃N hChigher ℓu,
      firstStrip_enlargeBound (abs_nonneg _) hC₂₃N hChigher ℓ₂,
      firstStrip_enlargeBound (abs_nonneg _) hC₂₃N hChigher ruu,
      firstStrip_enlargeBound (abs_nonneg _) hC₂₃N hChigher ru₂,
      firstStrip_enlargeBound (abs_nonneg _) hC₂₃N hChigher r₃,
      firstStrip_enlargeBound (abs_nonneg _) hC₂₃N hChigher φ₃,
      firstStrip_enlargeBound (abs_nonneg _) hC₂₃N hChigher ℓ₃,
      firstStrip_enlargeBound (abs_nonneg _) hC₂₃N hChigher r₄⟩

/- Historical compatibility with the previous existence-and-C³ contract.

/-- Compatibility projection from the original existence-and-C³ interface. -/
theorem firstStrip_correctedBasicEstimates
    (hExist : Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps)
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    type_of% (firstStrip_correctedBasicEstimates_of_riiE1E
      (firstStrip_riiE1E_of_existence hExist) n hn Λ hΛ) :=
  firstStrip_correctedBasicEstimates_of_riiE1E (firstStrip_riiE1E_of_existence hExist) n hn Λ hΛ

/-- The structural clauses of the attained mixed and power-chart solutions. -/
theorem firstStrip_correctedExistence
    (hExist : Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps)
    (n : ℕ) (hn : 4 ≤ n) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
        HasCenterData (b0D uIn) (phiCenterLog (b0c n))
          (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
        ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
          let c := b0c n
          let t := uEpsVal ε
          let d := (1 - ε) * c
          let m := 1 / (2 * (1 - d ^ 2))
          let I := regionIEpsSet c Λ uIn ε
          let S := regionIIEpsS1Set c Λ uIn ε
          let D := I ∪ S
          let power := coordVEpsMap c ε
          let T := (fun p : ℝ × ℝ => (p.1, power p.2)) '' S
          ∃ Ω r φ L R Φ : ℝ × ℝ → ℝ,
            uIn < t ∧
            IsDoubleNullSolution 3 Λ D Ω r φ ∧
            HasCenterData D (phiCenterLog d) Ω r φ ∧
            (∀ v, (t,v) ∈ D →
              r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1 - ε) * φb (toUV n (t,v))) ∧
            (∀ p ∈ D, 0 < partialV D r p) ∧
            IsDoubleNullSolution 3 Λ T L R Φ ∧
            (∀ p ∈ S, R (p.1,power p.2) = r p ∧ Φ (p.1,power p.2) = φ p ∧
              L (p.1,power p.2) = 2 * m * |power p.2| ^ (2 * m - 1) * Ω p) ∧
            (∀ q ∈ T, 0 < R q ∧ 0 < partialV T R q) := by
  obtain ⟨U,hU,e,he,_,_,hAttain⟩ := firstStrip_correctedBasicEstimates hExist n hn Λ hΛ
  refine ⟨U,hU,e,he,?_⟩
  intro uIn hu V₀ hV₀ Ωb rb φb hBg hCenter ε hε
  obtain ⟨_,_,hCone⟩ := hAttain uIn hu
  obtain ⟨Ω,r,φ,L,R,Φ,hTime,hSol,hCenterD,hTrace,hSlope,hChart,hFields,hPos,_,_,_,_,_⟩ :=
    hCone V₀ hV₀ Ωb rb φb hBg hCenter ε hε
  exact ⟨Ω,r,φ,L,R,Φ,hTime,hSol,hCenterD,hTrace,hSlope,hChart,hFields,hPos⟩
-/

/-- The structural and low-order quantitative clauses for the actual background quantified
by the corrected frozen statement. -/
theorem firstStrip_correctedFrozenBasicEstimates_of_riiE1E
    (hExist : Skel.RIIE1_E)
    (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, ∃ C > 0,
      ∀ uIn ∈ Ico (-U) 0, ∃ C_in > 0, ∀ V₀ > 0, ∀ Cbg Ωb rb φb ΩV rV φV,
        IsSection3to5Background n c Λ uIn V₀ Cbg Ωb rb φb ΩV rV φV →
        ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
          let t := uEpsVal ε
          let d := (1 - ε) * c
          let m := 1 / (2 * (1 - d ^ 2))
          let I := regionIEpsSet c Λ uIn ε
          let S := regionIIEpsS1Set c Λ uIn ε
          let D := I ∪ S
          let power := coordVEpsMap c ε
          let T := (fun p : ℝ × ℝ => (p.1, power p.2)) '' S
          ∃ Ω r φ L R Φ : ℝ × ℝ → ℝ,
            uIn < t ∧
            IsDoubleNullSolution 3 Λ D Ω r φ ∧
            HasCenterData D (phiCenterLog d) Ω r φ ∧
            (∀ v, (t,v) ∈ D →
              r (t,v) = rb (t,v) ∧ φ (t,v) = (1 - ε) * φb (t,v)) ∧
            (∀ p ∈ D, 0 < partialV D r p) ∧
            IsDoubleNullSolution 3 Λ T L R Φ ∧
            (∀ p ∈ S, R (p.1,power p.2) = r p ∧ Φ (p.1,power p.2) = φ p ∧
              L (p.1,power p.2) = 2 * m * |power p.2| ^ (2 * m - 1) * Ω p) ∧
            (∀ q ∈ T, 0 < R q ∧ 0 < partialV T R q) ∧
            (∀ p ∈ S,
              let γ := lapseGamma D Ω r
              |γ p - gammaA d Λ p| ≤
                |p.1| ^ ((2 - alphaC d) / 2) * (|p.2| ^ (d ^ 2) * |p.1| ^ (-d ^ 2) + |p.1| ^ 2)⁻¹ ∧
              |partialV D r p - dvRA d Λ p| ≤
                |p.1| ^ ((2 - alphaC d) / 2) * (1 + |p.1| ^ (d ^ 2 + 2) * |p.2| ^ (-d ^ 2)) ∧
              C⁻¹ * (|p.2| ^ (d ^ 2) * |p.1| ^ (-d ^ 2) + |p.1| ^ 2)⁻¹ ≤ γ p ∧
              γ p ≤ C * (|p.2| ^ (d ^ 2) * |p.1| ^ (-d ^ 2) + |p.1| ^ 2)⁻¹ ∧
              C⁻¹ * (1 + |p.1| ^ (d ^ 2 + 2) * |p.2| ^ (-d ^ 2)) ≤ partialV D r p ∧
              partialV D r p ≤ C * (1 + |p.1| ^ (d ^ 2 + 2) * |p.2| ^ (-d ^ 2)) ∧
              |r p - -p.1 / 2| ≤ C * |p.1| ^ (d ^ 2 + 2) ∧
              |partialU D r p + 1 / 2| ≤ C * |p.1| ^ 2) ∧
            (∀ q ∈ T,
              let γ := lapseGamma T L R
              let lΩ := fun z => Real.log (L z)
              C⁻¹ * |q.1| ≤ R q ∧ R q ≤ C * |q.1| ∧
              C⁻¹ * (|q.1| ^ 2 + |q.2| ^ (2 * m - 1) * |q.1| ^ (-d ^ 2))⁻¹ ≤ γ q ∧
              γ q ≤ C * (|q.1| ^ 2 + |q.2| ^ (2 * m - 1) * |q.1| ^ (-d ^ 2))⁻¹ ∧
              C⁻¹ * (|q.1| ^ (d ^ 2 + 2) + |q.2| ^ (2 * m - 1)) ≤ partialV T R q ∧
              partialV T R q ≤ C * (|q.1| ^ (d ^ 2 + 2) + |q.2| ^ (2 * m - 1)) ∧
              C⁻¹ * |q.1| ^ (d ^ 2) ≤ L q ∧ L q ≤ C * |q.1| ^ (d ^ 2) ∧
              |partialU T Φ q - (d / |q.1|)| ≤ C * |q.1| ^ (1 - alphaC d) ∧
              |partialV T Φ q| ≤
                C * (|q.2| ^ (m - 1) * |q.1| ^ (-(1 / 2) : ℝ) + |q.1| ^ (d ^ 2 + 1)) ∧
              |partialU T (partialV T Φ) q| ≤
                C * (|q.2| ^ (m - 1) * |q.1| ^ (-(3 / 2) : ℝ) + |q.1| ^ (d ^ 2)) ∧
              |partialU T lΩ q| ≤ C * |q.1| ^ (-1 : ℝ) ∧
              |partialU T (partialU T R) q| ≤ C * |q.1|) ∧
            (∀ p ∈ S,
              |lapseGammaBar D r p| ≤ C ∧ |partialU D φ p| ≤ C * |p.1| ^ (-1 : ℝ)) ∧
            (∀ v, (uIn,v) ∈ S →
              |φ (uIn,v)| ≤ C_in ∧ |bondiDr1 D r φ (uIn,v)| ≤ C_in ∧
              |bondiDr2 D r φ (uIn,v)| ≤ C_in ∧ |bondiDr3 D r φ (uIn,v)| ≤ C_in) ∧
            FirstStripFrozenHigherBounds c Λ uIn ε C T rb L R Φ := by
  have hcEq : c = b0c n := by
    have hSq := hcn.trans (b0c_sq_eq n hn).symm
    have hSum := add_pos hc (b0Par_c_pos n hn)
    have hProd : (c - b0c n) * (c + b0c n) = 0 := by nlinarith only [hSq]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hProd).resolve_right hSum.ne')
  subst c
  obtain ⟨UE,hUE,eE,heE,C,hC,hAttain⟩ := firstStrip_correctedBasicEstimates_of_riiE1E hExist n hn Λ hΛ
  obtain ⟨UD,hUD,hDomain⟩ := RiiOwnerA.riiBc_domain n hn Λ hΛ
  obtain ⟨UG,hUG,_,eG,heG,_,hCurve⟩ :=
    MiscBGB.bgStrip_curve_inclusion hn (b0Par_c_sq n hn) hΛ
  refine ⟨min UE (min UD UG),lt_min hUE (lt_min hUD hUG),min eE eG,lt_min heE heG,C,hC,?_⟩
  intro uIn hu
  have huE : uIn ∈ Ico (-UE) 0 :=
    ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  obtain ⟨C_in,hC_in,hAttain⟩ := hAttain uIn huE
  refine ⟨C_in,hC_in,?_⟩
  intro V₀ hV₀ Cbg Ωb rb φb ΩV rV φV hBg ε hε t d m I S D power T
  have huD : uIn ∈ Ico (-UD) 0 :=
    ⟨(neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans hu.1,hu.2⟩
  have huG : |uIn| ≤ UG := by
    rw [abs_of_neg hu.2]
    exact (neg_le.mp hu.1).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hεE : ε ∈ Ioo 0 (min eE (eps1 uIn)) :=
    ⟨hε.1,hε.2.trans_le (min_le_min (min_le_left _ _) le_rfl)⟩
  have hεG : ε ≤ eG :=
    (hε.2.trans_le (min_le_left _ _)).le.trans (min_le_right eE eG)
  have hD := hDomain (b0c n) (b0c_sq_eq n hn) uIn huD
  obtain ⟨hFull, hSol, _, _, _, hCenter, hPhysical, _⟩ :=
    firstStrip_fullConeBackground hn hΛ hu.2 hV₀ hBg hD
  obtain ⟨Ω,r,φ,L,R,Φ,hTime,hS,hC,hTrace,hSlope,hChart,hFields,hPos,hPhysicalBounds,hChartBounds,
    hBondi,hIncoming,hHigher⟩ := hAttain V₀ hV₀ _ _ _ (hFull ▸ hSol) hCenter ε hεE
  refine ⟨Ω,r,φ,L,R,Φ,hTime,hS,hC,?_,hSlope,hChart,hFields,hPos,hPhysicalBounds,hChartBounds,
    hBondi,hIncoming,?_⟩
  · intro v hv
    have hCurveMem := hCurve ε uIn t hε.1 hεG huG ⟨hTime.le,le_rfl⟩
    have htCurve : t ≤ vCurve d Λ t := by
      simpa only [d, Eps290.vCurveEps_eq_vCurve, cEps] using hCurveMem.2.2.1
    have hEnd : vCurve d Λ t < 0 := by
      rw [← show vCurveEps (b0c n) Λ ε t = vCurve d Λ t from
        congrFun (Eps290.vCurveEps_eq_vCurve (b0c n) Λ ε) t]
      have hK : 0 < (4 : ℝ) ^ (zC (b0c n) - 1) * |Λ| ^ (1 / (b0c n) ^ 2) :=
        mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
      exact hCurveMem.2.2.2.trans_lt (neg_lt_zero.mpr
        (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr (uEps_neg hε.1).ne) _)))
    have hp : (t,v) ∈ b0D uIn := by
      rcases hv with hp | hp
      · exact ⟨hTime.le,hp.2.2.1,hp.2.2.2.trans_lt hEnd⟩
      · exact ⟨hTime.le,htCurve.trans hp.2.2.1,hp.2.2.2.trans_lt hEnd⟩
    obtain ⟨hr,hφ⟩ := hTrace v hv
    exact ⟨hr.trans (hPhysical _ hp).2.1, hφ.trans (congrArg _ (hPhysical _ hp).2.2)⟩
  · have hD' : regionI (b0c n) Λ uIn ∪ CriticalCollapse.regionII (b0c n) Λ uIn = b0D uIn := hD
    have hs := hBg.1 3 (by norm_num)
    have hv := hBg.2.2.2.2.2.1
    rw [hD'] at hs hv
    exact hHigher Ωb rb φb hD' (fun p hp => (hPhysical p hp).2.1.symm) hs hv

/- Historical compatibility with the previous existence-and-C³ contract.

/-- Compatibility projection from the original existence-and-C³ interface. -/
theorem firstStrip_correctedFrozenBasicEstimates
    (hExist : Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps)
    (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    type_of% (firstStrip_correctedFrozenBasicEstimates_of_riiE1E
      (firstStrip_riiE1E_of_existence hExist) n hn c hc hcn Λ hΛ) :=
  firstStrip_correctedFrozenBasicEstimates_of_riiE1E
    (firstStrip_riiE1E_of_existence hExist) n hn c hc hcn Λ hΛ

/-- The structural existence clauses for the actual background quantified
by the corrected frozen statement. -/
theorem firstStrip_correctedFrozenExistence
    (hExist : Skel.P_region_ii_epsilon_part_1_proposition_existence_and_c3_uV_eps)
    (n : ℕ) (hn : 4 ≤ n) (c : ℝ) (hc : 0 < c)
    (hcn : c ^ 2 = (2 * (n : ℝ) - 1) / (2 * n)) (Λ : ℝ) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0,
      ∀ uIn ∈ Ico (-U) 0, ∀ V₀ > 0, ∀ Cbg Ωb rb φb ΩV rV φV,
        IsSection3to5Background n c Λ uIn V₀ Cbg Ωb rb φb ΩV rV φV →
        ∀ ε ∈ Ioo (0 : ℝ) (min e (eps1 uIn)),
          let t := uEpsVal ε
          let d := (1 - ε) * c
          let m := 1 / (2 * (1 - d ^ 2))
          let I := regionIEpsSet c Λ uIn ε
          let S := regionIIEpsS1Set c Λ uIn ε
          let D := I ∪ S
          let power := coordVEpsMap c ε
          let T := (fun p : ℝ × ℝ => (p.1, power p.2)) '' S
          ∃ Ω r φ L R Φ : ℝ × ℝ → ℝ,
            uIn < t ∧
            IsDoubleNullSolution 3 Λ D Ω r φ ∧
            HasCenterData D (phiCenterLog d) Ω r φ ∧
            (∀ v, (t,v) ∈ D →
              r (t,v) = rb (t,v) ∧ φ (t,v) = (1 - ε) * φb (t,v)) ∧
            (∀ p ∈ D, 0 < partialV D r p) ∧
            IsDoubleNullSolution 3 Λ T L R Φ ∧
            (∀ p ∈ S, R (p.1,power p.2) = r p ∧ Φ (p.1,power p.2) = φ p ∧
              L (p.1,power p.2) = 2 * m * |power p.2| ^ (2 * m - 1) * Ω p) ∧
            (∀ q ∈ T, 0 < R q ∧ 0 < partialV T R q) := by
  obtain ⟨U,hU,e,he,_,_,hAttain⟩ := firstStrip_correctedFrozenBasicEstimates hExist n hn c hc hcn Λ hΛ
  refine ⟨U,hU,e,he,?_⟩
  intro uIn hu V₀ hV₀ Cbg Ωb rb φb ΩV rV φV hBg ε hε
  obtain ⟨_,_,hCone⟩ := hAttain uIn hu
  obtain ⟨Ω,r,φ,L,R,Φ,hTime,hSol,hCenter,hTrace,hSlope,hChart,hFields,hPos,_,_,_,_,_⟩ :=
    hCone V₀ hV₀ Cbg Ωb rb φb ΩV rV φV hBg ε hε
  exact ⟨Ω,r,φ,L,R,Φ,hTime,hSol,hCenter,hTrace,hSlope,hChart,hFields,hPos⟩
-/

end CriticalCollapse.Cond
