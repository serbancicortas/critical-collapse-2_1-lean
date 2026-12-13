module

public import CriticalCollapse.Proofs.RrChainB.FirstStripConstructedContract
public import CriticalCollapse.Proofs.BnChainB.EarlyWeightDomains
public import CriticalCollapse.Proofs.NonColl.CentreNormalization

@[expose] public section
namespace CriticalCollapse.BnChainB

open Set B0 B0x287 DoubleNull Elem EpsChainB Geom LocRi191 NCData RrChainA RrChainB
  RrChainC RrChainD Rrx294

/-- Graph node BNCD-Z (BNCD-CLOSE §3.3, Z₃–Z₄). On the
prescribed first strip, the full corrected RR-64-B1 construction
gives a compact-parameter first-order bound in the power chart.
The logarithmic derivative includes the actual anomaly, which is
bounded on the inherited chart interval. -/
theorem bncdZ_first_strip_native_rows {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, ∃ e > 0, e ≤ 1/16 ∧
    ∀ uIn ∈ Ico (-U) 0, ∀ {εa εb : ℝ}, 0 < εa → εb < e →
    ∃ M ≥ (1 : ℝ),
    ∀ V₀ > 0, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ (b0P n uIn V₀) Ωb rb φb →
      HasCenterData (b0D uIn) (phiCenterLog (b0c n)) (paperLapse n Ωb) (rb ∘ toUV n) (φb ∘ toUV n) →
    ∀ ε ∈ Icc εa εb, ε < eps1 uIn →
    let c := b0c n
    let t := uEps ε
    let ce := cEps c ε
    let b := 1-ce^2
    let S := firstStrip c Λ uIn ε
    let X := vCurveEps c Λ ε t
    let P := kM uIn t X
    let F := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
    let T := F '' S
    let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
    t < X ∧ X < 0 ∧
    ∃ Ω r φ : ℝ × ℝ → ℝ,
      IsDoubleNullSolution 3 Λ P Ω r φ ∧
      HasCenterData P (phiCenterLog ce) Ω r φ ∧
      (∀ v ∈ Icc t X, r (t,v) = rb (toUV n (t,v)) ∧ φ (t,v) = (1-ε)*φb (toUV n (t,v))) ∧
      let L := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
      IsDoubleNullSolution 3 Λ T L (r ∘ w) (φ ∘ w) ∧
      ∀ q ∈ T, M⁻¹ ≤ L q ∧ L q ≤ M ∧ 0 ≤ r (w q) ∧ r (w q) ≤ M ∧
        |partialV T (r ∘ w) q| + |partialV T (φ ∘ w) q| +
          |partialV T (fun z => Real.log (L z)) q| ≤ M := by
  obtain ⟨US,hUS,e,he,he16,_,_,_,_,Cr,hCr,_,_,lo,hlo,hi,hhi,C,hC,B,hB,J₀,hJ₀,hStrip⟩ :=
    rr64B1_constructedSourceContract hn hΛ 1 zero_le_one
  let U := min US (1/2)
  refine ⟨U,lt_min hUS (by norm_num),e,he,he16,?_⟩
  intro uIn hu εa εb ha hb
  let l := (2 : ℝ)^(-(1/εa))
  have hl : 0 < l := Real.rpow_pos_of_pos (by norm_num) _
  let Z := max 1 (|Λ|^2)
  have hZ : 1 ≤ Z := le_max_left _ _
  let G := Z^(2*(n : ℝ))
  let D₀ := l^(-(1/2) : ℝ)
  have hG : 0 ≤ G := Real.rpow_nonneg (zero_le_one.trans hZ) _
  have hD₀ : 0 ≤ D₀ := Real.rpow_nonneg hl.le _
  let M := 2+Cr+(lo*l)⁻¹+hi+hi*(1+G)+(B+C)*(1+G*D₀)+J₀
  have hM : 1 ≤ M := by
    dsimp only [M]
    have hInv : 0 ≤ (lo*l)⁻¹ := inv_nonneg.mpr (mul_pos hlo hl).le
    have hMetric : 0 ≤ hi*(1+G) := by positivity
    have hScalar : 0 ≤ (B+C)*(1+G*D₀) := by positivity
    linarith only [hCr,hhi,hJ₀,hInv,hMetric,hScalar]
  refine ⟨M,hM,?_⟩
  intro V₀ hV₀ Ωb rb φb hs hcCentre ε hε hCap c t ce b S X P F T w
  have hε0 : 0 < ε := ha.trans_le hε.1
  have hε16 : ε ≤ 1/16 := hε.2.trans (hb.le.trans he16)
  have huS : uIn ∈ Ico (-US) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans hu.1,hu.2⟩
  have hu1 : |uIn| ≤ 1 := by
    have h := (neg_le_neg (min_le_right US (1/2))).trans hu.1
    rw [abs_of_neg hu.2]
    linarith
  have huSmall : -1 < uIn := by
    have h := (neg_le_neg (min_le_right US (1/2))).trans hu.1
    linarith
  have heps : ε ∈ Ioo 0 (min e (eps1 uIn)) := ⟨hε0,lt_min (hε.2.trans_lt hb) hCap⟩
  obtain ⟨δ,XL,Ωm,rm,φm,hData,d,_,hI,hRI,hCen,hOut,hP,hS,hPhys,hPower,
    hEnergy,hRadius,hMetric,hPoint,hHat⟩ := hStrip uIn huS V₀ hV₀ Ωb rb φb hs hcCentre ε heps
  let Ω := d.lapse
  let r := d.radius
  let φ := d.scalar
  let L := fun q => Ω (w q)/(b*(-(w q).2)^(b-1))
  let a := ce^2
  let m := 1/(2*b)
  let K := (curveCoeffEps c Λ ε)^b
  let β := 2-alphaC ce
  let Vc := fun u => -(K*|u|^β)
  let uc := fun V => -(|V|/K)^(1/β)
  have ht := uEps_neg hε0
  have hut : uIn < t := ((bn01_between_iff hu.2 huSmall hε0).mpr hCap).1
  have hDom : d.domain = P := Subset.antisymm d.sub hP
  have hCentre := NonColl.nonCollapsingDataDefinition_centerNormalization hut
    (fun u hu' => by
      have hNeg : -u ≠ 0 := neg_ne_zero.mpr (hu'.2.trans_lt ht).ne
      exact (differentiableAt_id.neg.log hNeg).const_mul _) d
  obtain ⟨hc₀,hc₁⟩ := rrP_sourceParameterBounds hn (b0c_sq_eq n hn)
  have hShift := rrP_parameterShifts hc₀ hc₁ hε0.le hε16
  have ha₀ : 3/4 ≤ a := hShift.2.2.2.1.le
  have ha₁ : a < 1 := hShift.2.2.2.2.1.trans_lt hc₁
  have hce : ce ≠ 0 := sq_pos_iff.mp ((by norm_num : (0:ℝ) < 3/4).trans_le ha₀)
  have hb₀ : 0 < b := sub_pos.mpr ha₁
  have hm₁ : 1 ≤ m := (le_div_iff₀ (by positivity : 0 < 2*b)).2 (by dsimp only [b]; linarith)
  have hmN : m ≤ n := by
    have hIndex : 1-c^2 = (2*(n:ℝ))⁻¹ := by
      change 1-b0c n^2 = _
      rw [b0c_sq_eq n hn]
      field_simp
      ring
    have hGap : (2*(n:ℝ))⁻¹ ≤ b := by dsimp only [b,ce]; linarith only [hIndex,hShift.2.2.2.2.1]
    apply (div_le_iff₀ (by positivity : 0 < 2*b)).2
    have hh := mul_le_mul_of_nonneg_left hGap (show 0 ≤ 2*(n:ℝ) by positivity)
    rw [mul_inv_cancel₀ (by positivity : 2*(n:ℝ) ≠ 0)] at hh
    linarith only [hh]
  have hβ := (Riid288.curveC_exponents ha₀ ha₁).2.1
  obtain ⟨hK,hKZ⟩ := firstStripPower_coefficient_uniform (c := c) (eps := ε) hΛ ha₀ ha₁
  have hT : T = {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ Vc q.1 ≤ q.2 ∧ q.2 ≤ Vc t} :=
    firstStripPower_eq_realFirstStrip hΛ hce ha₁ ht
  have hUT (u : ℝ) (hu' : u ∈ Icc uIn t) : l ≤ |u| ∧ |u| ≤ 1 := by
    have hneg := hu'.2.trans_lt ht
    have htL := (bn01_lower_bound ha).2 ε hε
    constructor
    · rw [abs_of_neg ht] at htL
      rw [abs_of_neg hneg]
      exact htL.trans (neg_le_neg hu'.2)
    · have hle : |u| ≤ |uIn| := by
        rw [abs_of_neg hneg,abs_of_neg hu.2]
        exact neg_le_neg hu'.1
      exact hle.trans hu1
  have hVBound (q : ℝ × ℝ) (hq : q ∈ T) : |q.2| ≤ Z := by
    have hq' := hT ▸ hq
    have hnq : q.2 < 0 := hq'.2.2.2.trans_lt
      (neg_neg_of_pos (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _)))
    have hF := hq'.2.2.1
    change -(K*|q.1|^β) ≤ q.2 at hF
    rw [abs_of_neg hnq]
    exact (neg_le.mp hF).trans ((mul_le_of_le_one_right hK.le
      (Real.rpow_le_one (abs_nonneg _) (hUT q.1 ⟨hq'.1,hq'.2.1⟩).2 hβ.le)).trans hKZ)
  have hPow (q : ℝ × ℝ) (hq : q ∈ T) :
      |q.2|^(m-1) ≤ G ∧ |q.2|^(2*m-1) ≤ G := by
    have hBound (j : ℝ) (hj : 0 ≤ j) (hjn : j ≤ 2*(n:ℝ)) : |q.2|^j ≤ G :=
      (Real.rpow_le_rpow (abs_nonneg _) (hVBound q hq) hj).trans
        (Real.rpow_le_rpow_of_exponent_le hZ hjn)
    have hnR : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact ⟨hBound _ (by linarith) (by linarith),hBound _ (by linarith) (by linarith)⟩
  obtain ⟨src,z,hz,_,_,_,_,_,_,hMap,_,_,hAnomaly,hCorrected⟩ := hHat
  have hWidth : t < X := (lt_add_of_pos_right _ hData.eta_pos).trans_le hData.eta_right
  have hX : X < 0 := vCurveEps_neg c Λ ε t hΛ hce ht
  refine ⟨hWidth,hX,Ω,r,φ,?_,?_,?_,hPower,?_⟩
  · simpa only [hDom] using d.solution
  · simpa only [hDom] using hCentre
  · intro v hv
    have hv' : (t,v) ∈ regionIEps uIn t c Λ ε := ⟨hut.le,le_rfl,hv⟩
    exact hOut v hv'
  · intro q hq
    have hq' := hT ▸ hq
    have hU := hUT q.1 ⟨hq'.1,hq'.2.1⟩
    have hUPos := hl.trans_le hU.1
    obtain ⟨s,⟨hs,hs'⟩,_⟩ := realFirstStrip_matchingPoint ht hK hβ hq'
    obtain ⟨hs₀,_⟩ := realFirstStrip_horizontal ht hK hβ hq' hs hs'
    have hsid : uc q.2 = s := Prio12.strip2B_realFirstStripMatchingTime hK hβ hs₀ hs'
    have hUInv : |q.1|^(-(1/2):ℝ) ≤ D₀ :=
      Real.rpow_le_rpow_of_nonpos hl hU.1 (by norm_num)
    have hSInv : |uc q.2|^(-(1/2):ℝ) ≤ D₀ := by
      rw [hsid]
      exact Real.rpow_le_rpow_of_nonpos hl (hUT s ⟨hq'.1.trans hs.1,hs.2⟩).1 (by norm_num)
    have hap : 0 ≤ a := sq_nonneg ce
    have hAPow : |q.1|^(a+1) ≤ 1 := Real.rpow_le_one hUPos.le hU.2 (by positivity)
    have hRPow : |q.1|^(a+2) ≤ 1 := Real.rpow_le_one hUPos.le hU.2 (by positivity)
    have hL₀ : lo*l ≤ L q := by
      refine le_trans ?_ (hMetric q hq).2.2.1
      exact mul_le_mul_of_nonneg_left (hU.1.trans (by
        simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hUPos hU.2 ha₁.le)) hlo.le
    have hL₁ : L q ≤ hi := (hMetric q hq).2.2.2.trans
      (mul_le_of_le_one_right hhi.le (Real.rpow_le_one hUPos.le hU.2 hap))
    have hR := (hMetric q hq).2.1
    have hRv : |partialV T (r ∘ w) q| ≤ hi*(1+G) := by
      rw [abs_of_nonneg (le_trans (by positivity) hR.1)]
      exact hR.2.trans (mul_le_mul_of_nonneg_left (add_le_add hRPow (hPow q hq).2) hhi.le)
    have hVTerm (x : ℝ) (hxp : 0 ≤ x) (hx : x^(-(1/2):ℝ) ≤ D₀) :
        |q.2|^(m-1)*x^(-(1/2):ℝ) ≤ G*D₀ :=
      mul_le_mul (hPow q hq).1 hx (Real.rpow_nonneg hxp _) hG
    have hΦ : |partialV T (φ ∘ w) q| ≤ C*(1+G*D₀) :=
      (hPoint q hq).2.1.trans (mul_le_mul_of_nonneg_left
        (by simpa only [add_comm] using add_le_add (hVTerm _ (abs_nonneg _) hUInv) hAPow) hC.le)
    let A := fun v => ε*(2-ε)*Real.log (2*partialV src.domain src.radius (t,v))
    let H := fun y => if firstStripPowerV c ε t < y then A (outgoingPowerInverse m y)
      else A (outgoingPowerInverse m (firstStripPowerV c ε t))
    let J := Icc z (firstStripPowerV c ε (epsilonSeam c Λ ε))
    let g := derivWithin H J q.2
    let ell := fun y => Real.log (L y)
    have hJ : |g| ≤ J₀ :=
      ((hAnomaly _ (hMap hq)).2).trans (mul_le_of_le_one_right hJ₀.le (hε16.trans (by norm_num)))
    have hClean := (hCorrected q hq).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    change |partialV T ell q-g| + |partialV T ell (uc q.2,q.2)-g| ≤
      B*(|q.1|^(a+1)+|q.2|^(m-1)*|uc q.2|^(-(1/2):ℝ)) at hClean
    have hLog : |partialV T ell q| ≤ B*(1+G*D₀)+J₀ := by
      have hRaw := (le_add_of_nonneg_right (abs_nonneg (partialV T ell (uc q.2,q.2)-g))).trans hClean
      have hBound := hRaw.trans (mul_le_mul_of_nonneg_left
        (add_le_add hAPow (hVTerm _ (abs_nonneg _) hSInv)) hB.le)
      have ht := abs_add_le (partialV T ell q-g) g
      rw [sub_add_cancel] at ht
      exact ht.trans (add_le_add hBound hJ)
    have hRadiusBound : 0 ≤ r (w q) ∧ r (w q) ≤ 1+Cr := by
      obtain ⟨p,hp,rfl⟩ := hq
      have hrEq := (hRadius p hp).1
      change r (w (F p)) = r p at hrEq
      rw [hrEq]
      have hpP : p ∈ P := d.sub (hS hp)
      have hrErr := (hEnergy p hp).2.2.2.2.1
      have hpu := (hUT p.1 ⟨hpP.1,hpP.2.1⟩).2
      have hpPow : |p.1|^(a+2) ≤ 1 := Real.rpow_le_one (abs_nonneg _) hpu (by positivity)
      have hh := (le_abs_self _).trans (hrErr.trans (mul_le_of_le_one_right hCr.le hpPow))
      have hCentreP : HasCenterData P (phiCenterLog ce) Ω r φ := by simpa only [hDom] using hCentre
      exact ⟨(hCentreP.1 p hpP).1,by linarith only [hh,hpu]⟩
    have hAinv := inv_nonneg.mpr (mul_pos hlo hl).le
    have hMetricPos : 0 ≤ hi*(1+G) := by positivity
    have hScalarPos : 0 ≤ (B+C)*(1+G*D₀) := by positivity
    refine ⟨(inv_anti₀ (inv_pos.mpr (mul_pos hlo hl)) (by dsimp [M]; linarith)).trans ?_,
      hL₁.trans ?_,hRadiusBound.1,hRadiusBound.2.trans ?_,?_⟩
    · simpa only [inv_inv] using hL₀
    · dsimp [M]; linarith
    · dsimp [M]; linarith
    · have hh := add_le_add (add_le_add hRv hΦ) hLog
      have hsum : hi*(1+G)+C*(1+G*D₀)+(B*(1+G*D₀)+J₀) ≤ M := by
        dsimp [M]
        rw [add_mul]
        linarith
      exact hh.trans hsum

end CriticalCollapse.BnChainB
