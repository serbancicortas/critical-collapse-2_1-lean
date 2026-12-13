module

public import CriticalCollapse.Proofs.RiEps.Gamma

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 4): the first-u
exponential conversion for the actual gamma difference, with the frozen
within-domain derivative. -/
theorem gamma_log_conversion_partialU {D : Set (ℝ × ℝ)} {g ge : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D p)
    (dg : DifferentiableWithinAt ℝ g D p) (de : DifferentiableWithinAt ℝ ge D p)
    (hg : 0 < g p) (he : 0 < ge p) :
    let Xi := fun q => Real.log (ge q)-Real.log (g q)
    partialU D (fun q => ge q-g q) p =
      partialU D g p*(Real.exp (Xi p)-1)+g p*Real.exp (Xi p)*partialU D Xi p := by
  dsimp only
  rw [partialU_sub hD de dg,
    partialU_sub hD (de.log he.ne') (dg.log hg.ne'),
    GT03.partialU_log hD de he.ne',GT03.partialU_log hD dg hg.ne',
    Real.exp_sub,Real.exp_log he,Real.exp_log hg]
  field_simp
  ring

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 4): the two actual
second-order gamma difference identities follow from finite C2 fields.
All five mixed and three pure-u terms are retained; no derivative of
Xi or exponential-product identity is assumed as a proof premise. -/
theorem gammaDifference_second_jets
    {D : Set (ℝ × ℝ)} {g ge : ℝ × ℝ → ℝ}
    (hD : UniqueDiffOn ℝ D) (hG : ContDiffOn ℝ 2 g D)
    (hGE : ContDiffOn ℝ 2 ge D)
    (hg : ∀ q ∈ D, 0 < g q) (he : ∀ q ∈ D, 0 < ge q)
    {p : ℝ × ℝ} (hp : p ∈ D) :
    let Xi := fun q => Real.log (ge q)-Real.log (g q)
    partialU D (partialV D (fun q => ge q-g q)) p =
      partialU D (partialV D g) p*(Real.exp (Xi p)-1)+
      partialU D g p*Real.exp (Xi p)*partialV D Xi p+
      partialV D g p*Real.exp (Xi p)*partialU D Xi p+
      g p*Real.exp (Xi p)*(partialU D Xi p*partialV D Xi p+partialU D (partialV D Xi) p) ∧
    partialU D (partialU D (fun q => ge q-g q)) p =
      partialU D (partialU D g) p*(Real.exp (Xi p)-1)+
      2*partialU D g p*Real.exp (Xi p)*partialU D Xi p+
      g p*Real.exp (Xi p)*((partialU D Xi p)^2+partialU D (partialU D Xi) p) := by
  intro Xi
  have hXi : ContDiffOn ℝ 2 Xi D :=
    (hGE.log (fun q hq => (he q hq).ne')).sub (hG.log (fun q hq => (hg q hq).ne'))
  have dg := (hG.differentiableOn (by norm_num)) p hp
  have dgu := differentiableWithinAt_partialU hG hD hp
  have dgv := differentiableWithinAt_partialV hG hD hp
  have dx := (hXi.differentiableOn (by norm_num)) p hp
  have dxu := differentiableWithinAt_partialU hXi hD hp
  have dxv := differentiableWithinAt_partialV hXi hD hp
  have hU : EqOn (partialU D (fun q => ge q-g q))
      (fun q => partialU D g q*(Real.exp (Xi q)-1)+g q*Real.exp (Xi q)*partialU D Xi q) D := by
    intro q hq
    exact gamma_log_conversion_partialU (hD q hq)
      ((hG.differentiableOn (by norm_num)) q hq) ((hGE.differentiableOn (by norm_num)) q hq)
      (hg q hq) (he q hq)
  have hV : EqOn (partialV D (fun q => ge q-g q))
      (fun q => partialV D g q*(Real.exp (Xi q)-1)+g q*Real.exp (Xi q)*partialV D Xi q) D := by
    intro q hq
    exact gamma_log_conversion_partialV (hD q hq)
      ((hG.differentiableOn (by norm_num)) q hq) ((hGE.differentiableOn (by norm_num)) q hq)
      (hg q hq) (he q hq)
  constructor
  · have hd := (dgv.hasFDerivWithinAt.mul (dx.hasFDerivWithinAt.exp.sub_const 1)).add
      ((dg.hasFDerivWithinAt.mul dx.hasFDerivWithinAt.exp).mul dxv.hasFDerivWithinAt)
    have H := partialU_eq_of_hasFDerivWithinAt hd (hD p hp)
    change partialU D (fun q => partialV D g q*(Real.exp (Xi q)-1)+
      g q*Real.exp (Xi q)*partialV D Xi q) p = _ at H
    rw [partialU_congr hV hp,H]
    simp only [add_apply,smul_apply,smul_eq_mul]
    change (partialV D g p*(Real.exp (Xi p)*partialU D Xi p)+
      (Real.exp (Xi p)-1)*partialU D (partialV D g) p)+
      (g p*Real.exp (Xi p)*partialU D (partialV D Xi) p+
        partialV D Xi p*(g p*(Real.exp (Xi p)*partialU D Xi p)+
          Real.exp (Xi p)*partialU D g p)) = _
    ring
  · have hd := (dgu.hasFDerivWithinAt.mul (dx.hasFDerivWithinAt.exp.sub_const 1)).add
      ((dg.hasFDerivWithinAt.mul dx.hasFDerivWithinAt.exp).mul dxu.hasFDerivWithinAt)
    have H := partialU_eq_of_hasFDerivWithinAt hd (hD p hp)
    change partialU D (fun q => partialU D g q*(Real.exp (Xi q)-1)+
      g q*Real.exp (Xi q)*partialU D Xi q) p = _ at H
    rw [partialU_congr hU hp,H]
    simp only [add_apply,smul_apply,smul_eq_mul]
    change (partialU D g p*(Real.exp (Xi p)*partialU D Xi p)+
      (Real.exp (Xi p)-1)*partialU D (partialU D g) p)+
      (g p*Real.exp (Xi p)*partialU D (partialU D Xi) p+
        partialU D Xi p*(g p*(Real.exp (Xi p)*partialU D Xi p)+
          Real.exp (Xi p)*partialU D g p)) = _
    ring

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, Step 4): simultaneous
numerical bounds for all three u gamma-difference product rules. L is
the logarithmic factor and J its common square majorant. -/
theorem gammaDifference_u_algebra
    {B U V w eps L J g gu gv guv guu ex em xu xv xuv xuu : ℝ}
    (hB : 0 ≤ B) (hU : 0 < U) (hV : 0 < V) (hw : 0 ≤ w)
    (heps : 0 ≤ eps) (heps1 : eps ≤ 1) (hL : 1 ≤ L) (hL2 : L^2 ≤ J)
    (hg : |g| ≤ B*w) (hgu : |gu| ≤ B*w/U) (hgv : |gv| ≤ B*w/V)
    (hguv : |guv| ≤ B*w/(U*V)) (hguu : |guu| ≤ B*w/U^2*L)
    (hex : |ex| ≤ B) (hem : |em| ≤ B*eps*L)
    (hxu : |xu| ≤ B*eps/U) (hxv : |xv| ≤ B*eps/V)
    (hxuv : |xuv| ≤ B*eps*J/(U*V)) (hxuu : |xuu| ≤ B*eps*J/U^2) :
    |gu*em+g*ex*xu| ≤ (B^2+B^3)*eps*w/U*L ∧
    |guv*em+gu*ex*xv+gv*ex*xu+g*ex*(xu*xv+xuv)| ≤
      (B^2+3*B^3+B^4)*eps*w/(U*V)*J ∧
    |guu*em+2*gu*ex*xu+g*ex*(xu^2+xuu)| ≤
      (B^2+3*B^3+B^4)*eps*w/U^2*J := by
  have hL0 : 0 ≤ L := le_trans (by norm_num) hL
  have hLL : L ≤ L^2 := by nlinarith only [mul_nonneg hL0 (sub_nonneg.mpr hL)]
  have hLJ : L ≤ J := hLL.trans hL2
  have hJ : 1 ≤ J := hL.trans hLJ
  have hJ0 : 0 ≤ J := le_trans (by norm_num) hJ
  have he2 : eps^2 ≤ eps := by nlinarith only [mul_nonneg heps (sub_nonneg.mpr heps1)]
  have h1 : |gu*em+g*ex*xu| ≤ (B^2+B^3)*eps*w/U*L := by
    calc
      _ ≤ |gu| *|em|+|g| *|ex| *|xu| := by simpa only [abs_mul] using abs_add_le (gu*em) (g*ex*xu)
      _ ≤ (B*w/U)*(B*eps*L)+(B*w)*B*(B*eps/U) := by gcongr
      _ = B^2*eps*w/U*L+B^3*eps*w/U := by ring
      _ ≤ B^2*eps*w/U*L+B^3*eps*w/U*L := by
        exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hL)
      _ = _ := by ring
  have h2 : |guv*em+gu*ex*xv+gv*ex*xu+g*ex*(xu*xv+xuv)| ≤
      (B^2+3*B^3+B^4)*eps*w/(U*V)*J := by
    calc
      _ ≤ |guv| *|em|+|gu| *|ex| *|xv|+|gv| *|ex| *|xu|+
          |g| *|ex| *(|xu| *|xv|+|xuv|) := by
        have h1 := abs_add_le (guv*em) (gu*ex*xv)
        have h2 := abs_add_le (guv*em+gu*ex*xv) (gv*ex*xu)
        have h3 := abs_add_le (guv*em+gu*ex*xv+gv*ex*xu) (g*ex*(xu*xv+xuv))
        have h4 := abs_add_le (xu*xv) xuv
        simp only [abs_mul] at h1 h2 h3 h4
        exact h3.trans (add_le_add (h2.trans (add_le_add h1 le_rfl))
          (mul_le_mul_of_nonneg_left h4 (by positivity)))
      _ ≤ (B*w/(U*V))*(B*eps*L)+(B*w/U)*B*(B*eps/V)+
          (B*w/V)*B*(B*eps/U)+(B*w)*B*((B*eps/U)*(B*eps/V)+B*eps*J/(U*V)) := by gcongr
      _ = B^2*eps*w/(U*V)*L+2*B^3*eps*w/(U*V)+
          B^4*eps^2*w/(U*V)+B^3*eps*w/(U*V)*J := by ring
      _ ≤ B^2*eps*w/(U*V)*J+(2*B^3*eps*w/(U*V))*J+
          (B^4*eps*w/(U*V))*J+B^3*eps*w/(U*V)*J := by
        apply add_le_add (add_le_add (add_le_add (by gcongr)
          (le_mul_of_one_le_right (by positivity) hJ)) ?_) le_rfl
        calc
          _ ≤ B^4*eps*w/(U*V) := by gcongr
          _ ≤ _ := le_mul_of_one_le_right (by positivity) hJ
      _ = _ := by ring
  refine ⟨h1,h2,?_⟩
  calc
    _ ≤ |guu| *|em|+2*|gu| *|ex| *|xu|+|g| *|ex| *(|xu|^2+|xuu|) := by
      have h1 := abs_add_le (guu*em) (2*gu*ex*xu)
      have h2 := abs_add_le (guu*em+2*gu*ex*xu) (g*ex*(xu^2+xuu))
      have h3 : |xu^2+xuu| ≤ |xu|^2+|xuu| :=
        (abs_add_le _ _).trans (by rw [abs_pow])
      simp only [abs_mul,show |(2:ℝ)| = 2 by norm_num] at h1 h2
      exact h2.trans (add_le_add h1 (mul_le_mul_of_nonneg_left h3 (by positivity)))
    _ ≤ (B*w/U^2*L)*(B*eps*L)+2*(B*w/U)*B*(B*eps/U)+
        (B*w)*B*((B*eps/U)^2+B*eps*J/U^2) := by gcongr
    _ = B^2*eps*w/U^2*L^2+2*B^3*eps*w/U^2+B^4*eps^2*w/U^2+
        B^3*eps*w/U^2*J := by ring
    _ ≤ B^2*eps*w/U^2*J+(2*B^3*eps*w/U^2)*J+(B^4*eps*w/U^2)*J+
        B^3*eps*w/U^2*J := by
      apply add_le_add (add_le_add (add_le_add (by gcongr)
        (le_mul_of_one_le_right (by positivity) hJ)) ?_) le_rfl
      calc
        _ ≤ B^4*eps*w/U^2 := by gcongr
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hJ
    _ = _ := by ring

/-- Graph node RIE-DU (RIEOPEN-CLOSE §4.3, D-gamma-u): all three
actual gamma difference families have their registered weights once the
reviewed logarithmic-difference intermediates are supplied. The constant
is fixed before the fields, point, epsilon and theta. This auxiliary
performs the complete exponential conversion; deriving the Xi jets from
the full graph predecessors remains a separate obligation. -/
theorem gammaDifference_u_of_logJets (B : ℝ) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ {D : Set (ℝ × ℝ)} {g ge : ℝ × ℝ → ℝ},
      UniqueDiffOn ℝ D → ContDiffOn ℝ 2 g D → ContDiffOn ℝ 2 ge D →
      (∀ q ∈ D, 0 < g q) → (∀ q ∈ D, 0 < ge q) →
      ∀ {p : ℝ × ℝ}, p ∈ D → ∀ {U V X s eps theta : ℝ},
      0 < U → 0 < V → 1 ≤ X → 0 ≤ eps → eps ≤ 1 → 0 < theta → theta ≤ 1 →
      let Xi := fun q => Real.log (ge q)-Real.log (g q)
      |g p| ≤ B*X^s → |partialU D g p| ≤ B*X^s/U →
      |partialV D g p| ≤ B*X^s/V →
      |partialU D (partialV D g) p| ≤ B*X^s/(U*V) →
      |partialU D (partialU D g) p| ≤ B*X^s/U^2*(1+Real.log X) →
      Real.exp (Xi p) ≤ B → |Real.exp (Xi p)-1| ≤ B*eps*(1+Real.log X) →
      |partialU D Xi p| ≤ B*eps/U → |partialV D Xi p| ≤ B*eps/V →
      |partialU D (partialV D Xi) p| ≤ B*eps*theta⁻¹/(U*V)*X^(4*theta) →
      |partialU D (partialU D Xi) p| ≤ B*eps*(theta⁻¹)^2/U^2*X^theta →
      |partialU D (fun q => ge q-g q) p| ≤ C*eps*theta⁻¹/U*X^(s+4*theta) ∧
      |partialU D (partialV D (fun q => ge q-g q)) p| ≤
        C*eps*(theta⁻¹)^2/(U*V)*X^(s+4*theta) ∧
      |partialU D (partialU D (fun q => ge q-g q)) p| ≤
        C*eps*(theta⁻¹)^2/U^2*X^(s+4*theta) := by
  let K1 := B^2+B^3
  let K2 := B^2+3*B^3+B^4
  let C := 1+K1+K2
  have hK1 : 0 ≤ K1 := by dsimp [K1]; positivity
  have hK2 : 0 ≤ K2 := by dsimp [K2]; positivity
  have hC1 : K1 ≤ C := by dsimp [C]; linarith only [hK2]
  have hC2 : K2 ≤ C := by dsimp [C]; linarith only [hK1]
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro D g ge hD hG hGE hg he p hp U V X s eps theta hU hV hX heps heps1 ht ht1
    Xi hg0 hgu hgv hguv hguu hex hem hxu hxv hxuv hxuu
  have hX0 : 0 < X := lt_of_lt_of_le (by norm_num) hX
  have hL : 1 ≤ 1+Real.log X := by linarith only [Real.log_nonneg hX]
  have hi : 1 ≤ theta⁻¹ := (one_le_inv₀ ht).2 ht1
  have hi2 : theta⁻¹ ≤ (theta⁻¹)^2 := by
    nlinarith only [mul_nonneg (by positivity : 0 ≤ theta⁻¹) (sub_nonneg.mpr hi)]
  let J := (theta⁻¹)^2*X^(4*theta)
  have hlog := one_add_log_le_rpow hX ht ht1
  have hL2 : (1+Real.log X)^2 ≤ J := by
    calc
      _ ≤ (theta⁻¹*X^theta)^2 := pow_le_pow_left₀ (by linarith only [hL]) hlog 2
      _ = (theta⁻¹)^2*X^(2*theta) := by
        rw [mul_pow,← Real.rpow_mul_natCast hX0.le]
        congr 2
        ring
      _ ≤ J := by dsimp only [J]; gcongr; linarith only [ht]
  have hL1 : 1+Real.log X ≤ theta⁻¹*X^(4*theta) :=
    hlog.trans (by gcongr; linarith only [ht])
  have hex' : |Real.exp (Xi p)| ≤ B := by rwa [abs_of_pos (Real.exp_pos _)]
  have hxuv' : |partialU D (partialV D Xi) p| ≤ B*eps*J/(U*V) := by
    calc
      _ ≤ B*eps*theta⁻¹/(U*V)*X^(4*theta) := hxuv
      _ ≤ B*eps*(theta⁻¹)^2/(U*V)*X^(4*theta) := by gcongr
      _ = _ := by dsimp only [J]; ring
  have hxuu' : |partialU D (partialU D Xi) p| ≤ B*eps*J/U^2 := by
    calc
      _ ≤ B*eps*(theta⁻¹)^2/U^2*X^theta := hxuu
      _ ≤ B*eps*(theta⁻¹)^2/U^2*X^(4*theta) := by gcongr; linarith only [ht]
      _ = _ := by dsimp only [J]; ring
  have H := gammaDifference_u_algebra hB hU hV (Real.rpow_nonneg hX0.le s)
    heps heps1 hL hL2 hg0 hgu hgv hguv hguu hex' hem hxu hxv hxuv' hxuu'
  obtain ⟨Iuv,Iuu⟩ := gammaDifference_second_jets hD hG hGE hg he hp
  dsimp only at Iuv Iuu
  refine ⟨?_,?_,?_⟩
  · rw [gamma_log_conversion_partialU (hD p hp)
      ((hG.differentiableOn (by norm_num)) p hp) ((hGE.differentiableOn (by norm_num)) p hp)
      (hg p hp) (he p hp)]
    calc
      _ ≤ K1*eps*X^s/U*(1+Real.log X) := H.1
      _ ≤ C*eps*X^s/U*(theta⁻¹*X^(4*theta)) := by gcongr
      _ = _ := by rw [Real.rpow_add hX0]; ring
  · rw [Iuv]
    calc
      _ ≤ K2*eps*X^s/(U*V)*J := H.2.1
      _ ≤ C*eps*X^s/(U*V)*J := by gcongr
      _ = _ := by dsimp only [J]; rw [Real.rpow_add hX0]; ring
  · rw [Iuu]
    calc
      _ ≤ K2*eps*X^s/U^2*J := H.2.2
      _ ≤ C*eps*X^s/U^2*J := by gcongr
      _ = _ := by dsimp only [J]; rw [Real.rpow_add hX0]; ring

end CriticalCollapse.RiEps
