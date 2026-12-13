module

public import CriticalCollapse.Proofs.RrChainD.FirstStripAmbientFiniteBoundary
public import CriticalCollapse.Proofs.RrChainD.FirstStripAmbientFiniteResidual
public import CriticalCollapse.Proofs.RrChainD.FirstStripFinitePowerGradient
public import CriticalCollapse.Proofs.RrChainD.FirstStripCoveredEnergyImprovement

@[expose] public section

namespace CriticalCollapse.RrChainD
open Set MeasureTheory NCData DoubleNull Elem EpsChainB

/-- RR64B-CLOSE §§3.1–3.4. Both scalar bootstrap sublevels
improve on a covered test past using the finite matching rows of the
ambient solution. The standing curve coefficient A precedes the cutoffs. -/
theorem rr64b1_finiteScalarImprovement
    (n c Λ A Cr Cu Cd : ℝ) (hn : 4 ≤ n) (hc : c^2 = 1-1/(2*n))
    (hc₀ : 0 < c) (hΛ : Λ < 0) (hA : 0 ≤ A)
    (hCr : 0 ≤ Cr) (hCu : 0 ≤ Cu) (hCd : 0 ≤ Cd) :
    ∃ U > 0, ∃ E₀ > 0,
      ∀ eps ∈ Ioo (0:ℝ) E₀,
      let ce := cEps c eps
      let a := ce^2
      let b := 1-a
      let m := 1/(2*b)
      let α := alphaC ce
      let β := 2-α
      let K := (curveCoeffEps c Λ eps)^b
      let VC := fun u : ℝ => -(K*|u|^β)
      let uC := fun W : ℝ => -(|W|/K)^(1/β)
      let δ₁ := RiiEps.energyOne m
      let δ₂ := RiiEps.energyTwo m
      ∀ uIn ∈ Ico (-U) 0, ∀ Ω r φ : ℝ × ℝ → ℝ,
      let t := uEps eps
      let Full := {q : ℝ × ℝ | q ∈ regionIIEps uIn t c Λ eps ∧ q.2 ≤ vCurveEps c Λ eps t}
      ∀ {D P : Set (ℝ × ℝ)}, D ⊆ Full → D ⊆ P →
      let E := (fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)) '' D
      let w := fun q : ℝ × ℝ => (q.1,negativePowerChart b⁻¹ q.2)
      let rW := r ∘ w
      let θC := fun v => Real.sqrt (r (uCurve ce Λ v,v)) *
        partialV P φ (uCurve ce Λ v,v) / partialV P r (uCurve ce Λ v,v)
      let φC := fun u => φ (u,vCurve ce Λ u)
      let Φ := phiA ce Λ θC φC ∘ w
      let ψ := fun q => φ (w q)-Φ q
      let f := partialU E ψ
      let g := partialV E ψ
      let J := fun q : ℝ × ℝ => 2*m*|q.2|^(2*m-1)
      uIn < t →
      UniqueDiffOn ℝ P → ContDiffOn ℝ 2 r P → ContDiffOn ℝ 2 φ P →
      (∀ u ∈ Icc uIn t, let z := (u,vCurve ce Λ u)
        z ∈ D ∧ u ≤ z.2 ∧ 0 < r z ∧ 1/4 ≤ partialV P r z ∧
        |partialU P φ z-(-ce/u)*(1-Real.sqrt (z.2/u))| ≤ A*|u|^(1-α+α/(2*ce^2)) ∧
        |partialV P φ z-ce/(|z.2|+Real.sqrt (u*z.2))| ≤ A*|u|^(1-α) ∧
        abs (θC z.2^2*partialV P r z-ce^2/|z.2|) ≤ A*(|u|^(2-α)*|z.2|^(-1:ℝ)) ∧
        |r z-(z.2+|u|)/2| ≤ A*|u|^3 ∧
        |partialV P r z-1/2| ≤ A*|u|^β) →
      IsDoubleNullSolution 2 Λ D Ω r φ → (∀ q ∈ D, 0 < r q) →
      E ⊆ closure (interior E) →
      (∀ p ∈ E, {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2} ⊆ E) →
      ∀ p ∈ E,
      let Q := {q : ℝ × ℝ | q.1 ∈ Icc p.1 (uC p.2) ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ p.2}
      (∀ q ∈ Q,
        let da := J q*dvRA ce Λ (w q)
        |q.1|/4 ≤ rW q ∧ |rW q-|q.1|/2| ≤ Cr*|q.1|^(a+2) ∧
        |partialU E rW q+1/2| ≤ Cu*|q.1|^2 ∧
        |partialV E rW q-da| ≤ Cd*da*|q.1|^(2-α)) →
      (∫ q in Q, |q.1|⁻¹*(g q)^2 ∂(volume.prod volume)) ≤ |p.1|^δ₁ →
      (∀ W ∈ Icc (VC p.1) p.2, (∫ u in p.1..uC W, |u|^a*(f (u,W))^2) ≤ |p.1|^δ₂) →
      (∫ W in VC p.1..p.2, (g (p.1,W))^2) +
        (∫ q in Q, |q.1|⁻¹*(g q)^2 ∂(volume.prod volume)) ≤ (1/2)*|p.1|^δ₁ ∧
      (∫ u in p.1..uC p.2, |u|^a*(f (u,p.2))^2) ≤ (1/2)*|p.1|^δ₂ := by
  let T₀ := 2*Real.sqrt (1+A)
  let L₀ := 4*(1+A)
  have hT₀ : 0 ≤ T₀ := by dsimp [T₀]; positivity
  have hL₀ : 0 ≤ L₀ := by dsimp [L₀]; positivity
  have hc₁ : c^2 < 1 := by
    rw [hc]
    linarith only [one_div_pos.mpr (show 0 < 2*n by positivity)]
  obtain ⟨UP,hUP,P₀,hP₀,HP⟩ := rr64b1_finiteApproximateInputs c Λ T₀ L₀ hc₁ hΛ hT₀ hL₀
  obtain ⟨UR,hUR,ER,hER,R₀,hR₀,HR⟩ := rr64b1_ambientFiniteResidual n c Λ A hn hc hΛ hA
  obtain ⟨EW,hEW,hEW₁,HW⟩ := firstStrip_perturbedIndexWindow n hn
  let H := max 1 (|Λ|^2)
  have hH : 1 ≤ H := le_max_left _ _
  let P := 2*n*P₀
  let M₀ := 3*((2*A+H)+4*(A+1/4)+(2*A+H)*(4*(A+1/4)))*(1+A)
  let B₀ := 2*n*M₀*H^n+M₀
  let B := max (B₀^2*H^(2*n+1)) (B₀^2*n)+1
  have hB : 0 < B := by dsimp [B]; positivity
  let C := B+P+R₀+(4*Cu+4*Cr)+(4*Cd+8*Cr)*(n*(1+|Λ|))+2*n+n*|Λ|
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCB : B ≤ C := sub_nonneg.mp (show 0 ≤ C-B by dsimp [C]; ring_nf; positivity)
  have hCP : P ≤ C := sub_nonneg.mp (show 0 ≤ C-P by dsimp [C]; ring_nf; positivity)
  have hCR : R₀ ≤ C := sub_nonneg.mp (show 0 ≤ C-R₀ by dsimp [C]; ring_nf; positivity)
  have hCI : 4*Cu+4*Cr ≤ C := sub_nonneg.mp
    (show 0 ≤ C-(4*Cu+4*Cr) by dsimp [C]; ring_nf; positivity)
  have hCO : (4*Cd+8*Cr)*(n*(1+|Λ|)) ≤ C := sub_nonneg.mp
    (show 0 ≤ C-(4*Cd+8*Cr)*(n*(1+|Λ|)) by dsimp [C]; ring_nf; positivity)
  have hCN : 2*n ≤ C := sub_nonneg.mp (show 0 ≤ C-2*n by dsimp [C]; ring_nf; positivity)
  have hCΛ : n*|Λ| ≤ C := sub_nonneg.mp (show 0 ≤ C-n*|Λ| by dsimp [C]; ring_nf; positivity)
  obtain ⟨US,hUS,HS⟩ := realFirstStrip_scalarEnergyImprovement n (max 1 (|Λ|^2)) C hn
    (le_max_left _ _) hC
  let U := min (min UP UR) (min 1 US)
  let E₀ := min ER (min EW (1/2))
  refine ⟨U,lt_min (lt_min hUP hUR) (lt_min one_pos hUS),
    E₀,lt_min hER (lt_min hEW (by norm_num)),?_⟩
  intro eps he ce a b m α β K VC uC δ₁ δ₂ uIn huIn Ω r φ t Full D Pdom hDS hDP E w rW θC φC Φ ψ f g J
    hut hPdom hrP hφP hCurve hsol hRad hCl hPast p hp Q hGeo hBoot₁ hBoot₂
  have hu (s : ℝ) (hs : U ≤ s) : uIn ∈ Ico (-s) 0 :=
    ⟨(neg_le_neg hs).trans huIn.1,huIn.2⟩
  have he' (s : ℝ) (hs : E₀ ≤ s) : eps ∈ Ioo (0:ℝ) s := ⟨he.1,he.2.trans_le hs⟩
  have heR := he' ER (min_le_left _ _)
  have heW := he' EW ((min_le_right _ _).trans (min_le_left _ _))
  have heHalf := he' (1/2) ((min_le_right _ _).trans (min_le_right _ _))
  have huP := hu UP ((min_le_left _ _).trans (min_le_left _ _))
  have huR := hu UR ((min_le_left _ _).trans (min_le_right _ _))
  have heOne : eps ∈ Ioc (0:ℝ) 1 := ⟨he.1,heW.2.le.trans hEW₁⟩
  have hcePos : 0 < ce := mul_pos (by linarith only [heHalf.2]) hc₀
  obtain ⟨ha,ha1,hml,hmn,haEq⟩ := HW c hc eps ⟨heW.1.le,heW.2.le⟩
  have haEq' : RiiEps.alphaParameter m = α := by
    change RiiEps.squareParameter m*(RiiEps.squareParameter m+1) = a*(a+1)
    rw [haEq]
  have hce := sq_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 3/4) ha)
  have hb : 0 < b := sub_pos.mpr ha1
  have ht : t < 0 := uEps_neg he.1
  have hβ : 0 < β := (Riid288.curveC_exponents ha ha1).2.1
  obtain ⟨hK,hKb⟩ := firstStripPower_coefficient_uniform hΛ ha ha1
  let M := {q : ℝ × ℝ | uIn ≤ q.1 ∧ q.1 ≤ t ∧ VC q.1 ≤ q.2 ∧ q.2 ≤ VC t}
  let chart := fun q : ℝ × ℝ => (q.1,negativePowerChart b q.2)
  let Efull := chart '' Full
  have hE : Efull = M := firstStripPower_eq_realFirstStrip hΛ hce ha1 ht
  have hEsub : E ⊆ Efull := image_mono hDS
  have hEM : E ⊆ M := hE ▸ hEsub
  have hpM := hEM hp
  have hQE : Q ⊆ E := hPast p hp
  have hβ₁ : β ≤ 1 := by
    change 2-a*(a+1) ≤ 1
    nlinarith only [ha,sq_nonneg (a-3/4)]
  have hDiffFull : UniqueDiffOn ℝ Efull :=
    hE.symm ▸ (realFirstStrip_calculus hut ht hK hβ hβ₁).2.2.1
  have hNegFull (z : ℝ × ℝ) (hz : z ∈ Full) : z.2 < 0 :=
    firstStrip_negativeOutgoing hΛ he.1 hce z hz
  have hNeg (z : ℝ × ℝ) (hz : z ∈ D) : z.2 < 0 := hNegFull z (hDS hz)
  have hFullImage : w '' Efull = Full := by
    rw [show Efull = chart '' Full from rfl,Set.image_image]
    have hInv : EqOn (w ∘ chart) id Full := by
      intro z hz
      simp only [Function.comp_apply,w,chart,negativePowerChart_inverse hb.ne' (hNegFull z hz),
        Prod.eta,id_eq]
    change (w ∘ chart) '' Full = Full
    rw [hInv.image_eq,image_id]
  have hFullD : UniqueDiffOn ℝ Full := by
    rw [← hFullImage]
    have hNegImage : ∀ q ∈ Efull, q.2 < 0 := by
      rintro _ ⟨z,hz,rfl⟩
      exact neg_neg_of_pos (Real.rpow_pos_of_pos (neg_pos.mpr (hNegFull z hz)) _)
    exact (negativePowerChart_nullReparam (inv_pos.mpr hb) hNegImage 2).uniqueDiffOn_image
      (by norm_num) hDiffFull
  have hU (q : ℝ × ℝ) (hq : q ∈ E) : q.1 < 0 := (hEM hq).2.1.trans_lt ht
  have hV (q : ℝ × ℝ) (hq : q ∈ E) : q.2 < 0 :=
    (hEM hq).2.2.2.trans_lt (neg_neg_of_pos (mul_pos hK
      (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) β)))
  have hSize {q : ℝ × ℝ} (hq : q ∈ E) : |q.1| ≤ U := by
    rw [abs_of_neg (hU q hq)]
    exact neg_le.mp (huIn.1.trans (hEM hq).1)
  have hsolE := (negativePowerChart_solution_iff hb hNeg 2).2 hsol
  have hDiff := hsolE.2.1
  have hRadE {q : ℝ × ℝ} (hq : q ∈ E) : 0 < rW q := by
    obtain ⟨z,hz,rfl⟩ := hq
    have hz₂ := hNeg z hz
    simpa only [rW, Function.comp_apply,w, negativePowerChart_inverse hb.ne' hz₂, Prod.eta]
      using hRad z hz
  have hu₁ : -1 ≤ uIn :=
    (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _))).trans huIn.1
  have hCurveRows (u : ℝ) (hu' : u ∈ Icc uIn t) :=
    (hCurve u hu')
  have hAmbient : ∀ u ∈ Icc uIn t, let z := (u,vCurve ce Λ u)
      z ∈ Pdom ∧ u ≤ z.2 ∧ 0 < r z ∧ 1/4 ≤ partialV Pdom r z ∧
      |partialU Pdom φ z-(-ce/u)*(1-Real.sqrt (z.2/u))| ≤ A*|u|^(1-α+α/(2*ce^2)) ∧
      |partialV Pdom φ z-ce/(|z.2|+Real.sqrt (u*z.2))| ≤ A*|u|^(1-α) ∧
      abs (θC z.2^2*partialV Pdom r z-ce^2/|z.2|) ≤ A*(|u|^(2-α)*|z.2|^(-1:ℝ)) := by
    intro u hu'
    obtain ⟨hz,huv,hrz,hν,hφu,hφv,hθ,_,_⟩ := hCurveRows u hu'
    exact ⟨hDP hz,huv,hrz,hν,hφu,hφv,hθ⟩
  obtain ⟨hθReg,hφReg,hθ,hφC⟩ :=
    rr64b1_finiteTraceWeights hΛ (sq_pos_of_ne_zero hce) ha1 hut ht hu₁ hA hPdom hrP hφP hAmbient
  obtain ⟨hPhys,hGrad⟩ := HP eps heOne uIn huP ha hut hFullD θC φC hθReg hφReg hθ hφC
  obtain ⟨hΦfull,hbounds⟩ := rr64b1_finitePowerGradient hΛ he.1 hn hP₀.le ha ha1 hmn
    hFullD (Subset.rfl : Efull ⊆ Efull) hDiffFull hPhys (fun q hq => ⟨(hGrad q hq).1,(hGrad q hq).2.1⟩)
  have hΦ := hΦfull.mono hEsub
  let φW := φ ∘ w
  have hφW : ContDiffOn ℝ 2 φW E := hsolE.2.2.2.2.1
  have hψ : ContDiffOn ℝ 2 ψ E := hφW.sub hΦ
  have hΦU := contDiffOn_partialU (n := 1) hΦ hDiff
  have hΦV := contDiffOn_partialV (n := 1) hΦ hDiff
  have hf := (contDiffOn_partialU (n := 1) hψ hDiff).continuousOn
  have hg := (contDiffOn_partialV (n := 1) hψ hDiff).continuousOn
  let κ := m*(4 : ℝ)^(-2*a)*|Λ| *(a+2)⁻¹
  let C₀ := fun q : ℝ × ℝ => |q.1|⁻¹*J q+κ*|q.1|^(a+1)
  let F := fun q => 2*partialU E (partialV E Φ) q-|q.1|⁻¹*partialV E Φ q+C₀ q*partialU E Φ q
  let R := fun q => partialU E rW q/rW q+|q.1|⁻¹
  let S := fun q => partialV E rW q/rW q-2*J q*dvRA ce Λ (w q)/|q.1|
  have hm : 2 ≤ m := by linarith only [hn,hml]
  have hκ : 0 ≤ κ := by
    dsimp [κ]
    positivity
  have hκC : κ ≤ C := by
    have hfour : (4 : ℝ)^(-2*a) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith only [ha])
    have hainv : (a+2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [ha])
    calc
      κ ≤ n*1*|Λ| *1 := by
        dsimp only [κ]
        gcongr
      _ = n*|Λ| := by ring
      _ ≤ C := hCΛ
  have hIndex : 2*m*(1-ce^2) = 1 := by change 2*(1/(2*b))*b = 1; field_simp
  have hwIndex : b⁻¹ = 2*m := by change b⁻¹ = 2*(1/(2*b)); field_simp
  have hUpow (e : ℝ) : ContinuousOn (fun q : ℝ × ℝ => |q.1|^e) E :=
    continuousOn_fst.abs.rpow_const (fun q hq => Or.inl (abs_ne_zero.mpr (hU q hq).ne))
  have hJ : ContinuousOn J E :=
    (continuousOn_snd.abs.rpow_const (fun q hq => Or.inl (abs_ne_zero.mpr (hV q hq).ne))).const_mul _
  have hInv : ContinuousOn (fun q : ℝ × ℝ => |q.1|⁻¹) E :=
    continuousOn_fst.abs.inv₀ (fun q hq => abs_ne_zero.mpr (hU q hq).ne)
  have hC₀ : ContinuousOn C₀ E := (hInv.mul hJ).add ((hUpow _).const_mul _)
  have hF : ContinuousOn F E :=
    (((contDiffOn_partialU (n := 0) hΦV hDiff).continuousOn.const_mul _).sub
      (hInv.mul hΦV.continuousOn)).add (hC₀.mul hΦU.continuousOn)
  have hr₂ : ContDiffOn ℝ 2 rW E := hsolE.2.2.2.1.of_le (by norm_num)
  have hR : ContinuousOn R E := (((contDiffOn_partialU (n := 1) hr₂ hDiff).continuousOn).div
    hr₂.continuousOn (fun q hq => (hRadE hq).ne')).add hInv
  have hS : ContinuousOn S E := by
    refine ((((contDiffOn_partialV (n := 1) hr₂ hDiff).continuousOn).div
      hr₂.continuousOn (fun q hq => (hRadE hq).ne')).sub hC₀).congr ?_
    intro q hq
    have H := Prio12.strip2B_realFirstStripWaveCoefficient (Λ := Λ) (hU q hq) (hV q hq) hIndex
    dsimp only [S,C₀,w,J,κ, a]
    rw [hwIndex, H]
    rfl
  have hCoeff : ∀ q ∈ Q, |partialU E Φ q| ≤ C*|q.1|⁻¹ ∧
      |partialV E Φ q| ≤ C*(|q.1|^(-(1/2:ℝ))*|q.2|^(m-1)) ∧
      |R q| ≤ C*|q.1|^a ∧
      |S q| ≤ C*(|q.1|^(1-α)*(|q.2|^(2*m-1)+|q.1|^(a+2))) := by
    intro q hq
    have hqE := hQE hq
    obtain ⟨hRu,hRv⟩ := hbounds q (hEsub hqE)
    have hΦq := hΦfull.differentiableOn (by norm_num) q (hEsub hqE)
    rw [← Model2.partialU_subset hEsub hDiff hqE hΦq] at hRu
    rw [← Model2.partialV_subset hEsub hDiff hqE hΦq] at hRv
    obtain ⟨hLower,hErr,hDu,hDv⟩ := hGeo q hq
    have hOne : |q.1| ≤ 1 := (hSize hqE).trans
      ((min_le_right _ _).trans (min_le_left _ _))
    have H := Prio12.strip2B_realFirstStripCoefficientBounds (n := n) (Λ := Λ)
      (rv := partialV E rW q) hCr hCu hCd hm hmn ha1.le hIndex (hU q hqE) hOne (hV q hqE) hLower hErr hDu
    have hDv' : |partialV E rW q-2*m*|q.2|^(2*m-1)*
        dvRA ce Λ (q.1,negativePowerChart (2*m) q.2)| ≤
        Cd*(2*m*|q.2|^(2*m-1)*dvRA ce Λ (q.1,negativePowerChart (2*m) q.2))*|q.1|^(2-α) := by
      simpa only [J,w,hwIndex] using hDv
    obtain ⟨hri,hro⟩ := H hDv'
    have hro' : |S q| ≤ (4*Cd+8*Cr)*(n*(1+|Λ|))*
        |q.1|^(1-α)*(|q.2|^(2*m-1)+|q.1|^(a+2)) := by
      simpa only [S,J,w,hwIndex, a,α, alphaC, mul_assoc] using hro
    refine ⟨hRu.trans (mul_le_mul_of_nonneg_right hCP (by positivity)),
      hRv.trans (mul_le_mul_of_nonneg_right hCP (by positivity)),
      hri.trans (mul_le_mul_of_nonneg_right hCI (by positivity)),hro'.trans ?_⟩
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right hCO (by positivity)
  have hMatch (u : ℝ) (hu' : u ∈ Icc uIn t) :
      let z := (u,vCurve ce Λ u)
      z ∈ D ∧ 0 < r z ∧ 1/4 ≤ partialV Pdom r z ∧ |z.2| ≤ |u| ∧ |u| ≤ 1 ∧
      |r z-(z.2+|u|)/2| ≤ A*|u|^3 ∧ |partialV Pdom r z-1/2| ≤ A*|u|^β ∧
      |partialV Pdom φ z-ce/(|z.2|+Real.sqrt (|u| * |z.2|))| ≤ A*|u|^(1-α) := by
    obtain ⟨hz,huv,hrz,hν,_,hφv,_,hRadRow,hSlope⟩ := hCurveRows u hu'
    have hu₀ := hu'.2.trans_lt ht
    have hv₀ := hNeg _ hz
    have hY : |vCurve ce Λ u| ≤ |u| := by
      rw [abs_of_neg hv₀,abs_of_neg hu₀]
      exact neg_le_neg huv
    have hX : |u| ≤ 1 := by
      rw [abs_of_neg hu₀]
      linarith only [hu₁,hu'.1]
    have hEq : |u| * |vCurve ce Λ u| = u*vCurve ce Λ u := by
      rw [abs_of_neg hu₀,abs_of_neg hv₀,neg_mul_neg]
    exact ⟨hz,hrz,hν,hY,hX,hRadRow,hSlope,by simpa only [hEq] using hφv⟩
  have hm₃ : 3 ≤ m := by linarith only [hml,hn]
  have hKphys : Riid288.curveK ce Λ ≤ H := (firstStrip_curveCoefficient_uniform hΛ ha).2
  obtain ⟨hL₁,hL₂⟩ := rr64b1_ambientFiniteBoundary hΛ he.1 ha ha1 hH hA hm₃ hmn
    hKb hcePos hut hDS hDP hsol.2.1 hPdom hrP hφP hKphys hMatch p hp
  obtain ⟨hF₁,hF₂⟩ := HR eps heR uIn huR hEsub hDiff hPdom hrP hφP hAmbient hut hΦfull hψ
    p hp δ₁ δ₂ hQE hBoot₁ hBoot₂
  let G := fun q => -F q-R q*partialV E φW q-S q*partialU E φW q
  have hWave (q : ℝ × ℝ) (hq : q ∈ E) :
      2*partialU E (partialV E ψ) q-|q.1|⁻¹*partialV E ψ q+C₀ q*partialU E ψ q = G q := by
    have H := (Prio12.strip2B_realFirstStripErrorWave hIndex hsolE hΦ
      (fun y hy => ⟨hU y hy,hV y hy⟩) (fun y hy => (hRadE hy).ne')).2 q hq
    have hw : w q = (q.1,negativePowerChart (2*m) q.2) := by dsimp only [w]; rw [hwIndex]
    dsimp only [G,S]
    rw [hw]
    exact H
  obtain ⟨hId₁,hId₂⟩ := firstStrip_pastEnergyIdentities (m := m) (a := a) (κ := κ)
    ht hK hβ hEM hDiff hCl hPast hψ hWave p hp
  have hSplitU (q : ℝ × ℝ) (hq : q ∈ E) :
      partialU E φW q = f q+partialU E Φ q := by
    have H := Loc4b.partialU_sub hDiff (hφW.differentiableOn (by norm_num))
      (hΦ.differentiableOn (by norm_num)) hq
    change f q = partialU E φW q-partialU E Φ q at H
    linarith only [H]
  have hSplitV (q : ℝ × ℝ) (hq : q ∈ E) :
      partialV E φW q = g q+partialV E Φ q := by
    have H := Loc4b.partialV_sub hDiff (hφW.differentiableOn (by norm_num))
      (hΦ.differentiableOn (by norm_num)) hq
    change g q = partialV E φW q-partialV E Φ q at H
    linarith only [H]
  have hTime {W : ℝ} (hW : W ∈ Icc (VC p.1) p.2) : uC W ≤ uC p.2 := by
    have hpNeg := hV p hp
    dsimp only [uC]
    apply neg_le_neg
    apply Real.rpow_le_rpow (by positivity) _ (by positivity)
    apply div_le_div_of_nonneg_right _ hK.le
    rw [abs_of_neg hpNeg,abs_of_neg (hW.2.trans_lt hpNeg)]
    exact neg_le_neg hW.2
  have hHorQ {W : ℝ} (hW : W ∈ Icc (VC p.1) p.2) :
      ∀ u ∈ uIcc p.1 (uC W), (u,W) ∈ Q := by
    have hpW : (p.1,W) ∈ M :=
      ⟨hpM.1,hpM.2.1,hW.1,hW.2.trans hpM.2.2.2⟩
    obtain ⟨x,⟨hx,hxW⟩,_⟩ := realFirstStrip_matchingPoint ht hK hβ hpW
    have hx' : uC W = x := Prio12.strip2B_realFirstStripMatchingTime hK hβ
      (hx.2.trans_lt ht) hxW
    intro u hu'
    rw [hx',uIcc_of_le hx.1] at hu'
    exact ⟨⟨hu'.1,(hu'.2.trans_eq hx'.symm).trans (hTime hW)⟩,
      ((realFirstStrip_horizontal ht hK hβ hpW hx hxW).2 u hu').2.2.1,hW.2⟩
  have hHor {W : ℝ} (hW : W ∈ Icc (VC p.1) p.2) :
      ∀ u ∈ uIcc p.1 (uC W), (u,W) ∈ E := fun u hu' => hQE (hHorQ hW u hu')
  have hVert {u : ℝ} (hu' : u ∈ uIcc p.1 (uC p.2)) :
      ∀ W ∈ uIcc (VC u) p.2, (u,W) ∈ E := by
    have hx := hHorQ ⟨hpM.2.2.1,le_rfl⟩ u hu'
    intro W hW
    rw [uIcc_of_le hx.2.1] at hW
    exact hQE ⟨hx.1,hW.1,hW.2⟩
  have huC : Continuous uC := by
    unfold uC
    exact ((continuous_abs.div_const K).rpow_const (fun _ => Or.inr (by positivity))).neg
  have hVC : Continuous VC := by
    unfold VC
    exact ((Real.continuous_rpow_const hβ.le).comp continuous_abs).const_mul K |>.neg
  have ho₁ : ContinuousOn (fun W => (g (p.1,W))^2) (uIcc (VC p.1) p.2) :=
    (hg.pow 2).comp (continuous_const.prodMk continuous_id).continuousOn (by
      intro W hW
      rw [uIcc_of_le hpM.2.2.1] at hW
      exact hHor hW _ left_mem_uIcc)
  have ho₂ : ContinuousOn (fun W => (g (uC W,W))^2) (uIcc (VC p.1) p.2) :=
    (hg.pow 2).comp (huC.prodMk continuous_id).continuousOn (by
      intro W hW
      rw [uIcc_of_le hpM.2.2.1] at hW
      exact hHor hW _ right_mem_uIcc)
  have hi₁ : ContinuousOn (fun u => |u|^a*(f (u,p.2))^2) (uIcc p.1 (uC p.2)) :=
    ((hUpow a).mul (hf.pow 2)).comp (continuous_id.prodMk continuous_const).continuousOn
      (hHor ⟨hpM.2.2.1,le_rfl⟩)
  have hi₂ : ContinuousOn (fun u => |u|^a*(f (u,VC u))^2) (uIcc p.1 (uC p.2)) :=
    ((hUpow a).mul (hf.pow 2)).comp (continuous_id.prodMk hVC).continuousOn
      (fun u hu' => hVert hu' _ left_mem_uIcc)
  have hModel := HS (m := m) (K := K) (κ := κ) (uIn := uIn) (uE := t)
    hml hmn hK hKb ht hκ hκC ((mul_le_mul_of_nonneg_left hmn (by norm_num)).trans hCN)
  simp only [haEq'] at hModel
  have haSquare : RiiEps.squareParameter m = a := haEq
  simp only [haSquare] at hModel
  let E₁ := ∫ W in VC p.1..p.2, (g (p.1,W))^2
  let E₂ := ∫ u in p.1..uC p.2, |u|^a*(f (u,p.2))^2
  let L₁ := ∫ W in VC p.1..p.2, (g (uC W,W))^2
  let L₂ := ∫ u in p.1..uC p.2, |u|^a*(f (u,VC u))^2
  have hBoundary₁ : L₁ ≤ B*|p.1|^(2+(4*m-1)/(4*m^2)) :=
    hL₁.trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)) (by positivity))
  have hBoundary₂ : L₂ ≤ B*|p.1|^((5*m-1)/(2*m^2)) :=
    hL₂.trans (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_add_of_nonneg_right zero_le_one)) (by positivity))
  have hG (q : ℝ × ℝ) (hq : q ∈ E) :
      G q = -(F q+R q*(g q+partialV E Φ q)+S q*(f q+partialU E Φ q)) := by
    dsimp only [G]
    rw [hSplitU q hq,hSplitV q hq]
    ring
  change (∫ W in VC p.1..p.2, (g (p.1,W))^2-(g (uC W,W))^2) =
    (∫ W in VC p.1..p.2, ∫ u in p.1..uC W,
      -|u|⁻¹*(g (u,W))^2+C₀ (u,W)*f (u,W)*g (u,W)-G (u,W)*g (u,W)) at hId₁
  change (∫ u in p.1..uC p.2, |u|^a*((f (u,p.2))^2-(f (u,VC u))^2)) =
    (∫ u in p.1..uC p.2, ∫ W in VC u..p.2,
      |u|^a*(-C₀ (u,W)*(f (u,W))^2+|u|⁻¹*f (u,W)*g (u,W)+G (u,W)*f (u,W))) at hId₂
  refine hModel p hpM ((hSize hp).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
    f g (partialU E Φ) (partialV E Φ) R S F
    (hf.mono hQE) (hg.mono hQE) (hΦU.continuousOn.mono hQE) (hΦV.continuousOn.mono hQE)
    (hR.mono hQE) (hS.mono hQE) (hF.mono hQE) hCoeff hBoot₁ hBoot₂
    (hF₁.trans (mul_le_mul_of_nonneg_right hCR (by positivity)))
    (hF₂.trans (mul_le_mul_of_nonneg_right hCR (by positivity))) E₁ E₂ L₁ L₂
    (hBoundary₁.trans (mul_le_mul_of_nonneg_right hCB (by positivity)))
    (hBoundary₂.trans (mul_le_mul_of_nonneg_right hCB (by positivity))) ?_ ?_
  · dsimp only [E₁,L₁]
    rw [← intervalIntegral.integral_sub ho₁.intervalIntegrable ho₂.intervalIntegrable]
    refine hId₁.trans ?_
    apply intervalIntegral.integral_congr
    intro W hW
    rw [uIcc_of_le hpM.2.2.1] at hW
    apply intervalIntegral.integral_congr
    intro u hu'
    have hq := hHor hW u hu'
    dsimp only
    rw [hG (u,W) hq]
    dsimp only [C₀,J]
    ring
  · dsimp only [E₂,L₂]
    rw [← intervalIntegral.integral_sub hi₁.intervalIntegrable hi₂.intervalIntegrable]
    have hId₂' := hId₂
    simp only [mul_sub] at hId₂'
    refine hId₂'.trans ?_
    apply intervalIntegral.integral_congr
    intro u hu'
    apply intervalIntegral.integral_congr
    intro W hW
    have hq := hVert hu' W hW
    dsimp only
    rw [hG (u,W) hq]
    dsimp only [C₀,J]
    ring

end CriticalCollapse.RrChainD
