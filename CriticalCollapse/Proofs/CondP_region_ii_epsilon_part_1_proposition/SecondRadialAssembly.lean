module

public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.SecondRadialDuhamel
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.SecondRadialMoments
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.SecondRadialCoefficient
public import CriticalCollapse.Proofs.CondP_region_ii_epsilon_part_1_proposition.SecondRadialCharacteristic
public import CriticalCollapse.Proofs.MiscBGB.FirstStripEpsilonChart
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.EpsChainB.Bootstrap
public import CriticalCollapse.Proofs.O2Chain.ChartConversion
public import CriticalCollapse.Proofs.O2Chain.BondiTransport

@[expose] public section

/- Adapted from CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Assembly. -/
namespace CriticalCollapse.Cond.FirstStripD2
open CriticalCollapse.O2Chain.FirstStripD2 CriticalCollapse.RiiEps.FirstStripD2

open Set MeasureTheory O2Chain

/-- The sharp characteristic estimate from the retained pointwise source envelopes.
The Duhamel formula and integrability use the actual physical fields. -/
theorem d2sharp_characteristic_bound
    {n L η loss outLoss Cw k B A Cb : ℝ} (hn : 4 ≤ n)
    (hη : 0 < η) (hloss : 0 < loss) (hlossη : loss ≤ η)
    (hout : outLoss ≤ 1/8) (hCw : 0 < Cw) (hk : 0 < k)
    (hB : 0 ≤ B) (hA : 0 < A) (hCb : 0 ≤ Cb) :
    let a := 1-1/(2*n)
    let h := a+2
    let β := h/(2*n)
    loss ≤ β/8 →
    ∃ C > 0, ∀ (u b v W e : ℝ), u ≤ b → b < 0 → -u ≤ 1 → W ∈ Ioc 0 1 →
      0 < e → W ≤ Cw*(-b)^β → W ≤ Cw*(-u)^β →
      ∀ {D De : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ},
        IsDoubleNullSolution 3 L D Ω r φ →
        IsDoubleNullSolution 3 L De Ωe re φe →
        (∀ t ∈ Icc u b, (t,v) ∈ D ∩ closure (interior D) ∧
          0 < r (t,v) ∧ 0 < partialV D r (t,v)) →
        (∀ t ∈ Icc u b, (t,v) ∈ De ∩ closure (interior De) ∧
          0 < re (t,v) ∧ 0 < partialV De re (t,v)) →
        let Q := fun t : ℝ => bondiRadial D r (bondiRadial D r φ) (t,v)
        let Ψ := fun t : ℝ => bondiRadial De re (bondiRadial De re φe) (t,v) - (1-e)*Q t
        let K := fun t : ℝ => Real.sqrt (re (t,v)/re (u,v)) *
          (partialV De re (t,v)/partialV De re (u,v))^2
        let F := fun t : ℝ => bondiSecondSource L De Ωe re φe (t,v) -
          (1-e)*bondiSecondSource L D Ω r φ (t,v)
        let G := fun t : ℝ => (1-e)*(bondiSecondCoefficient L De Ωe re (t,v) -
          bondiSecondCoefficient L D Ω r (t,v))*Q t
        let Y := W^(2*n-1)
        let X := fun s : ℝ => s^h
        let M := fun t : ℝ => Real.sqrt ((-t)/(-u))*((X (-t)+Y)/(X (-u)+Y))^2
        let J := fun t : ℝ => (-t)^(-3-loss) +
          W^(-outLoss)*(W^(-n)*((-t)^(-5/2-loss)*min 1 (Y/X (-t))))+
          W^(-outLoss)*(W^(-3*n)*(-t)^(-3/2-loss)*
            min 1 (X (-t)/Y)*(min 1 (Y/X (-t)))^3)
        let damp := fun t => (-u)^(-(1/2 : ℝ))*(X (-t)+Y)*(-t)^(a+3/2-loss)/(X (-u)+Y)^2
        let Θ := fun t : ℝ =>
          let s := -t
          let T := X s
          s^(-(2 : ℝ)) + s^(-(1/2 : ℝ))*W^(-3*n)*min 1 ((Y/T)^2) +
            if Y < T then T^(-(2 : ℝ))*(k*W^(2*n/h))^(-(1/2 : ℝ))*W^(n-1)*
              (s^(a+1)+s^(-(1/2 : ℝ))*W^(n-1)) else 0
        |K b*Ψ b| ≤ Cb*e*(W*(-u)^(-(25/4 : ℝ))) →
        (∀ t ∈ Icc u b, K t ≤ B*M t ∧ |F t| ≤ A*e*J t ∧
          K t*|G t| ≤ (A*e)*damp t*Θ t) →
        |Ψ u| ≤ C*e*((-u)^(-2-η)+W*(-u)^(-(25/4 : ℝ))) := by
  intro a h β hsmall
  have eh : 3-1/(2*n) = h := by dsimp [h,a]; ring
  obtain ⟨CF,hCF,HF⟩ := d2sharp_forcing_integral hn hCw hloss.le hout
    (by rwa [eh])
  obtain ⟨CG,hCG,HG⟩ := d2sharp_coefficient_integral hn hCw hk hloss hsmall
  let C := Cb+B*A*CF+CG*A+1
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro u b v W e hub hb hU hW he hcurve hwidth D De Ω r φ Ωe re φe sol sole hseg hsege
    Q Ψ K F G Y X M J damp Θ hBound hRows
  have hu : 0 < -u := neg_pos.mpr (hub.trans_lt hb)
  have hPower (t : ℝ) (ht : t ∈ Icc u b) : 0 < -t := neg_pos.mpr (ht.2.trans_lt hb)
  obtain ⟨cK,cF,cG,hT⟩ := d2sharp_transport_norm (e := e) sol sole hub hseg hsege
  have cK : ContinuousOn K (Icc u b) := cK
  have cF : ContinuousOn F (Icc u b) := cF
  have cG : ContinuousOn G (Icc u b) := cG
  have hT : |Ψ u| ≤ |K b*Ψ b| + (∫ t in u..b, K t*|F t|) + (∫ t in u..b, K t*|G t|) := hT
  have cM : ContinuousOn M (Icc u b) :=
    (continuousOn_id.neg.div_const _).sqrt.mul
      ((((continuousOn_id.neg.rpow_const (fun t ht => Or.inl (hPower t ht).ne')).add
        continuousOn_const).div_const _).pow 2)
  have hcF : ContinuousOn J (Icc u b) ∧
      (∫ t in u..b, M t*J t) ≤ CF*((-u)^(-2-loss)+W*(-u)^(-(25/4 : ℝ))) := by
    simpa only [eh,X,M,J,Y] using HF u b W hub hb hU hW.1 hW.2
      (by rwa [eh]) (by rwa [eh])
  let P := (-u)^(-2-loss)+W*(-u)^(-(25/4 : ℝ))
  have hF : (∫ t in u..b, K t*|F t|) ≤ (B*A*CF)*e*P := by
    calc
      _ ≤ ∫ t in u..b, (B*A*e)*(M t*J t) := by
        apply intervalIntegral.integral_mono_on hub
          ((cK.mul cF.abs).intervalIntegrable_of_Icc hub)
          ((continuousOn_const.mul (cM.mul hcF.1)).intervalIntegrable_of_Icc hub)
        intro t ht
        obtain ⟨hk',hf',_⟩ := hRows t ht
        have hK0 : 0 ≤ K t := by dsimp [K]; positivity
        change K t*|F t| ≤ (B*A*e)*(M t*J t)
        exact (mul_le_mul hk' hf' (abs_nonneg _) (hK0.trans hk')).trans_eq (by ring)
      _ = (B*A*e)*(∫ t in u..b, M t*J t) := intervalIntegral.integral_const_mul ..
      _ ≤ (B*A*e)*(CF*P) := mul_le_mul_of_nonneg_left hcF.2 (by positivity)
      _ = _ := by ring
  have hG : (∫ t in u..b, K t*|G t|) ≤ (CG*A)*e*P := by
    have hh := HG u b W (A*e) hub hb hU hW.1 hW.2 (mul_pos hA he) hcurve hwidth
      (fun t => K t*|G t|) (cK.mul cG.abs) (fun t ht => (hRows t ht).2.2)
    exact hh.trans_eq (by dsimp only [P]; ring)
  have hP0 : 0 ≤ P := add_nonneg (Real.rpow_nonneg hu.le _)
    (mul_nonneg hW.1.le (Real.rpow_nonneg hu.le _))
  have hW' : W*(-u)^(-(25/4 : ℝ)) ≤ P :=
    le_add_of_nonneg_left (Real.rpow_nonneg hu.le _)
  have hPη : P ≤ (-u)^(-2-η)+W*(-u)^(-(25/4 : ℝ)) :=
    add_le_add (Real.rpow_le_rpow_of_exponent_ge hu hU (by linarith)) le_rfl
  calc
    |Ψ u| ≤ _ := hT
    _ ≤ Cb*e*P + (B*A*CF)*e*P + (CG*A)*e*P :=
      add_le_add (add_le_add (hBound.trans (mul_le_mul_of_nonneg_left hW' (by positivity))) hF) hG
    _ ≤ C*e*P := by
      rw [show Cb*e*P+(B*A*CF)*e*P+(CG*A)*e*P = (Cb+B*A*CF+CG*A)*(e*P) by ring]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (mul_nonneg he.le hP0)).trans_eq (by dsimp only [C]; ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left hPη (by positivity)

end CriticalCollapse.Cond.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Boundary. -/
namespace CriticalCollapse.Cond.FirstStripD2
open CriticalCollapse.O2Chain.FirstStripD2 CriticalCollapse.RiiEps.FirstStripD2

open RiiEps

/-- The terminal datum with the outgoing-radius ratio from the target interface. -/
theorem d2sharp_terminal {n B Cw loss : ℝ}
    (hn : 4 ≤ n) (hB : 0 < B) (hCw : 0 < Cw) (hloss : 0 ≤ loss) :
    let a := 1-1/(2*n)
    let β := (a+2)/(2*n)
    let q := a^2+5*a/2+1+loss
    loss ≤ β →
    ∃ C > 0, ∀ x y b e R d z : ℝ,
      0 < x → x ≤ 1 → 0 < y → y ≤ 1 → 0 < b → 0 ≤ e →
      y ≤ Cw*b^β → y ≤ Cw*x^β →
      R ≤ B^2*(b/x) → 0 ≤ d →
      d ≤ B*y^(2*n-1)/(x^(a+2)+y^(2*n-1)) →
      |z| ≤ B*e*b^(-q-1/2) →
      |(Real.sqrt R*d^2)*z| ≤ C*e*(y*x^(-(25/4 : ℝ))) := by
  intro a β q hloss'
  let A := B^3
  let C := A*B*Cw^(q/β)*Cw^(n-3)
  refine ⟨C,by dsimp [C,A]; positivity,?_⟩
  intro x y b e R d z hx hx1 hy hy1 hb he hYb hYx hR hd hdY hz
  let X := x^(a+2)
  let Y := y^(2*n-1)
  have hX : 0 < X := Real.rpow_pos_of_pos hx _
  have hY : 0 ≤ Y := Real.rpow_nonneg hy.le _
  have hd' : d ≤ B*Y/X := hdY.trans
    (div_le_div_of_nonneg_left (by positivity) hX (le_add_of_nonneg_right hY))
  have hr : Real.sqrt (B^2*(b/x)) = B*(b^(1/2 : ℝ)*x^(-(1/2 : ℝ))) := by
    rw [Real.sqrt_mul (sq_nonneg B),Real.sqrt_sq hB.le,Real.sqrt_eq_rpow,
      Real.div_rpow hb.le hx.le, Real.rpow_neg hx.le, div_eq_mul_inv]
  have hy2 : Y^2 = y^(4*n-2) := by
    dsimp only [Y]
    rw [← Real.rpow_natCast,← Real.rpow_mul hy.le]
    congr 1
    norm_num
    ring
  have hx2 : x^(-(1/2 : ℝ))/X^2 = x^(-2*a-9/2) := by
    dsimp only [X]
    rw [← Real.rpow_natCast,← Real.rpow_mul hx.le,← Real.rpow_sub hx]
    congr 1
    norm_num
    ring
  have hK : |Real.sqrt R*d^2| ≤ A*b^(1/2 : ℝ)*(y^(4*n-2)*x^(-2*a-9/2)) := by
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ Real.sqrt (B^2*(b/x))*(B*Y/X)^2 :=
        mul_le_mul (Real.sqrt_le_sqrt hR) (pow_le_pow_left₀ hd hd' 2)
          (sq_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by
        rw [hr, div_pow, mul_pow, hy2, ← hx2]
        dsimp [A]
        ring
  have hbnd := retained_matching_boundary_bound (n := n) (C := Cw) (K := A) (B := B)
    hn hx hy hy1 hb he hloss hCw (by dsimp [A]; positivity) hB.le
    hloss' hYb hK hz
  have hwidth := retained_matching_boundary_width hn hx hx1 hy hCw hYx
  calc
    _ ≤ A*B*Cw^(q/β)*e*(y^(n-2)*x^(-2*a-9/2)) := hbnd.trans_eq (by ring)
    _ ≤ A*B*Cw^(q/β)*e*(Cw^(n-3)*y*x^(-(25/4 : ℝ))) :=
      mul_le_mul_of_nonneg_left hwidth (by positivity)
    _ = _ := by dsimp [C]; ring

end CriticalCollapse.Cond.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Charts. -/
namespace CriticalCollapse.Cond.FirstStripD2
open CriticalCollapse.O2Chain.FirstStripD2 CriticalCollapse.RiiEps.FirstStripD2

open Set B0 B0x287 DoubleNull Elem MiscBGB NCData O2Chain

/-- Pull an arbitrary admissible barred background back to its negative physical cone. -/
theorem d2sharp_background_solution {n : ℕ} (hn : 4 ≤ n) {L uIn V₀ : ℝ}
    (huIn : uIn < 0) (hV₀ : 0 < V₀) {Ω r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 3 L (b0P n uIn V₀) Ω r φ) :
    IsDoubleNullSolution 3 L (b0D uIn) (paperLapse n Ω) (r ∘ toUV n) (φ ∘ toUV n) := by
  let D := b0D uIn
  let T := toUV n '' D
  have hid : IsIncrDiffeoOn 4 (id : ℝ → ℝ) id univ univ :=
    ⟨ordConnected_univ,ordConnected_univ,⟨0,mem_univ _,1,mem_univ _,by norm_num⟩,
      fun _ _ => mem_univ _,fun _ _ => mem_univ _,fun _ _ => rfl,fun _ _ => rfl,
      contDiffOn_id,contDiffOn_id,fun _ _ _ _ h => h⟩
  have chart := background_power_chart 4 hn
  let rep : IsNullReparam 4 id id (b0Vchart n) (b0vOfV n) univ univ (Iio 0) (Iio 0) D T :=
    ⟨hid,chart,fun p hp => ⟨mem_univ _,hp.2.2⟩,rfl⟩
  have hsub : T ⊆ b0P n uIn V₀ := by
    intro p hp
    change p ∈ toUV n '' b0D uIn at hp
    rw [toUV_image_b0D (by omega : 1 ≤ n)] at hp
    exact ⟨hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.le.trans hV₀.le⟩
  have solT := Model2.isDoubleNullSolution_mono hsol hsub
    (rep.uniqueDiffOn_image (by norm_num) (uniqueDiffOn_b0D huIn))
  apply (isDoubleNullSolution_reparam_iff rep (fun _ _ => rfl) (fun _ _ => rfl) ?_).1 solT
  intro p hp
  have hv : p.2 < 0 := hp.2.2
  have hJ := background_inverse_power_jacobian n (b0Vchart_neg (n := n) hv)
  have hder := chart.derivWithin_inv_eq (by norm_num) (chart.mapsTo hv)
  rw [chart.leftInvOn hv,hJ] at hder
  change Ω (toUV n p) = paperLapse n Ω p /
    (derivWithin id univ p.1 * derivWithin (b0Vchart n) (Iio 0) p.2)
  rw [derivWithin_univ, deriv_id', one_mul, paperLapse, div_div, hder, inv_mul_cancel₀, div_one]
  exact (chart.derivWithin_pos (by norm_num) hv).ne'

/-- The common strip has the same points as the image of the physical strip occurring in
the target. The equality includes its capped outgoing edge. -/
theorem d2sharp_firstStripV_image {n : ℕ} {c L uIn e : ℝ}
    (hL : L < 0) (he : 0 < e) (hc : cEps c e ≠ 0) :
    EpsChainB.firstStripV n c L uIn e = toUV n '' RrChainC.firstStrip c L uIn e ∧
    EpsChainB.firstStripV n c L uIn e = firstStripCommonDomain n c L e uIn := by
  constructor
  · rfl
  · have hDomain :
      regionIIEps uIn (uEps e) c L e ∩ {p | p.2 ≤ vCurveEps c L e (uEps e)} =
      {p : ℝ × ℝ | p.1 ∈ Icc uIn (uEps e) ∧
        vCurveEps c L e p.1 ≤ p.2 ∧ p.2 ≤ vCurveEps c L e (uEps e)} := by
      ext p
      change (uIn ≤ p.1 ∧ p.1 ≤ uEps e ∧ vCurveEps c L e p.1 ≤ p.2 ∧ p.2 ≤ 0) ∧
          p.2 ≤ vCurveEps c L e (uEps e) ↔ _
      have hv := vCurveEps_neg c L e _ hL hc (uEps_neg he)
      exact ⟨fun ⟨⟨h₁,h₂,h₃,_⟩,h₄⟩ => ⟨⟨h₁,h₂⟩,h₃,h₄⟩,
        fun ⟨⟨h₁,h₂⟩,h₃,h₄⟩ => ⟨⟨h₁,h₂,h₃,(h₄.trans_lt hv).le⟩,h₄⟩⟩
    exact congrArg (fun A => toUV n '' A) hDomain

/-- First derivatives of the pulled-back perturbed fields, with the target's within-strip
derivatives in the common chart and the ambient derivatives in the physical chart. -/
theorem d2sharp_perturbed_partials {n : ℕ} (hn : 4 ≤ n)
    {S D : Set (ℝ × ℝ)} (hS : ∀ p ∈ S, p.2 < 0) (hSD : S ⊆ D)
    (hT : UniqueDiffOn ℝ (toUV n '' S)) {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ S) (hf : DifferentiableWithinAt ℝ f D p) :
    let inv := fun z : ℝ × ℝ => (z.1,b0vOfV n z.2)
    let T := toUV n '' S
    let z := toUV n p
    let J := 2*(n : ℝ)*|z.2|^(2*(n : ℝ)-1)
    (f ∘ inv) z = f p ∧
    partialU T (f ∘ inv) z = partialU D f p ∧
    partialV T (f ∘ inv) z = J * partialV D f p := by
  intro inv T z J
  have hinv {q : ℝ × ℝ} (hq : q ∈ S) : inv (toUV n q) = q :=
    Prod.ext rfl (b0vOfV_b0Vchart hn (hS q hq))
  have hMap : MapsTo inv T D := by
    rintro _ ⟨q,hq,rfl⟩
    rw [hinv hq]
    exact hSD hq
  have hNeg : MapsTo Prod.snd T (Iio 0) := by
    rintro _ ⟨q,hq,rfl⟩
    exact b0Vchart_neg (hS q hq)
  have hz : z ∈ T := mem_image_of_mem _ hp
  have hχ := ((background_power_chart 2 hn).contDiffOn_inv.differentiableOn
    (by norm_num) z.2 (hNeg hz)).hasDerivWithinAt
  rw [background_inverse_power_jacobian n (hNeg hz)] at hχ
  have hfp : DifferentiableWithinAt ℝ f D (z.1,b0vOfV n z.2) := by
    change DifferentiableWithinAt ℝ f D (inv z)
    rwa [hinv hp]
  obtain ⟨hU,hV⟩ := partial_comp_reparam (a := id) (b := b0vOfV n)
    (a' := 1) (I := univ) (hT z hz) (fun _ _ => mem_univ _) hNeg hMap
    (hasDerivWithinAt_id z.1 univ) hχ hfp
  change partialU T (f ∘ inv) z = 1 * partialU D f (inv z) at hU
  change partialV T (f ∘ inv) z = J * partialV D f (inv z) at hV
  rw [hinv hp, one_mul] at hU
  rw [hinv hp] at hV
  exact ⟨congrArg f (hinv hp),hU,hV⟩

/-- Match the difference operators in the skeleton to physical derivatives. -/
theorem d2sharp_difference_partials {n : ℕ} (hn : 4 ≤ n) {ε : ℝ}
    {S D De : Set (ℝ × ℝ)} (hS : ∀ p ∈ S, p.2 < 0) (hSD : S ⊆ D) (hSDe : S ⊆ De)
    (hT : UniqueDiffOn ℝ (toUV n '' S)) {f fe : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ S) (hf : DifferentiableWithinAt ℝ (f ∘ toUV n) D p)
    (hfe : DifferentiableWithinAt ℝ fe De p) :
    let T := toUV n '' S
    let z := toUV n p
    let inv := fun w : ℝ × ℝ => (w.1,b0vOfV n w.2)
    let scaled := fun w => (1-ε)*f w
    let c := b0c n
    let m := RrChainC.firstStripIndex c ε
    (fe ∘ inv) z = fe p ∧
    differenceU T (fe ∘ inv) scaled z =
      partialU De fe p-(1-ε)*partialU D (f ∘ toUV n) p ∧
    differenceV T n ε (fe ∘ inv) scaled z =
      chartVPartial m ((cEps c ε)^2) De fe p-
        (1-ε)*chartVPartial n (c^2) D (f ∘ toUV n) p := by
  intro T z inv scaled c m
  have hz : z ∈ T := mem_image_of_mem _ hp
  have hv := hS p hp
  let J := 2*(n : ℝ)*|z.2|^(2*(n : ℝ)-1)
  obtain ⟨hValue,hUe,hVe⟩ := d2sharp_perturbed_partials hn hS hSDe hT hp hfe
  have eq : EqOn ((f ∘ toUV n) ∘ inv) f T := by
    rintro _ ⟨q,hq,rfl⟩
    change f (toUV n (inv (toUV n q))) = f (toUV n q)
    rw [show inv (toUV n q) = q from Prod.ext rfl (b0vOfV_b0Vchart hn (hS q hq))]
  have hDiffF : DifferentiableWithinAt ℝ f T z := by
    have hinv : inv z = p := Prod.ext rfl (b0vOfV_b0Vchart hn hv)
    have hh : DifferentiableWithinAt ℝ (f ∘ toUV n) D (inv z) := hinv.symm ▸ hf
    have hdInv : DifferentiableWithinAt ℝ inv T z := by
      have hw := (background_power_chart 2 hn).contDiffOn_inv.differentiableOn
        (by norm_num) z.2 (b0Vchart_neg (n := n) hv)
      have hwa : DifferentiableAt ℝ (b0vOfV n) z.2 :=
        hw.differentiableAt (isOpen_Iio.mem_nhds (b0Vchart_neg hv))
      exact (differentiableAt_fst.prodMk (hwa.comp z differentiableAt_snd)).differentiableWithinAt
    have hm : MapsTo inv T D := by
      rintro _ ⟨q,hq,rfl⟩
      rw [show inv (toUV n q) = q from Prod.ext rfl (b0vOfV_b0Vchart hn (hS q hq))]
      exact hSD hq
    exact (hh.comp z hdInv hm).congr (fun w hw => (eq hw).symm) (eq hz).symm
  obtain ⟨_,hUf,hVf⟩ := d2sharp_perturbed_partials hn hS hSD hT hp hf
  rw [DoubleNull.partialU_congr eq hz] at hUf
  rw [DoubleNull.partialV_congr eq hz] at hVf
  change partialV T f z = J * partialV D (f ∘ toUV n) p at hVf
  change partialV T (fe ∘ inv) z = J * partialV De fe p at hVe
  have hJac : J = 2*(n : ℝ)*|p.2|^(c^2) := by
    dsimp only [J,z,toUV,c]
    rw [background_chart_power_weight hn]
  have hJacE : vEpsFactor n ε z.2 * J = 2*m*|p.2|^((cEps c ε)^2) := by
    simpa only [m, RrChainC.firstStripIndex, nEps, c, cEps, mul_pow,
      b0Par_c_sq n hn, J, z, toUV] using
      firstStrip_own_chart_jacobian hn (eps := ε) hv
  refine ⟨hValue,?_,?_⟩
  · simp only [differenceU,scaled]
    rw [GT03.partialU_const_mul (1-ε) (hT z hz) hDiffF,hUe,hUf]
  · simp only [differenceV,scaled]
    rw [GT03.partialV_const_mul (1-ε) (hT z hz) hDiffF,hVe,hVf,
      ← mul_assoc,hJacE,hJac]
    rfl

end CriticalCollapse.Cond.FirstStripD2

/- Adapted from CriticalCollapse.Proofs.CondRIIE1_D2SHARP.Physical. -/
namespace CriticalCollapse.Cond.FirstStripD2
open CriticalCollapse.O2Chain.FirstStripD2 CriticalCollapse.RiiEps.FirstStripD2

open Set B0 Elem O2Chain RiiEps MiscBGB

/-- Convert the physical v-weight in the corrected background jet to the common
outgoing label. -/
theorem d2sharp_angular_weight {n : ℕ} (hn : 4 ≤ n) {v : ℝ} (_hv : v < 0) :
    |v|^(-(3/2 : ℝ)) = |b0Vchart n v|^(-3*(n : ℝ)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold b0Vchart
  rw [abs_neg,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    ← Real.rpow_mul (abs_nonneg v)]
  congr 1
  field_simp

/-- The cap for the cubic source follows from the mixed lapse denominator. -/
theorem d2sharp_capped_gamma {s Y a B γ : ℝ}
    (hs : 0 < s) (hY : 0 < Y) (hB : 0 ≤ B) (hγ : 0 ≤ γ)
    (hΓ : γ ≤ B*s^a/(s^(a+2)+Y)) :
    |γ| *s^2 ≤ B*min 1 (s^(a+2)/Y) := by
  let X := s^(a+2)
  have hX : 0 < X := Real.rpow_pos_of_pos hs _
  have hXY := add_pos hX hY
  have hmain : γ*s^2 ≤ B*(X/(X+Y)) := by
    calc
      _ ≤ (B*s^a/(X+Y))*s^2 := mul_le_mul_of_nonneg_right hΓ (sq_nonneg _)
      _ = _ := by
        have hpow : s^a*s^2 = X := by rw [← Real.rpow_two,← Real.rpow_add hs]
        rw [← hpow]
        ring
  rw [abs_of_nonneg hγ]
  exact hmain.trans (mul_le_mul_of_nonneg_left
    (le_min ((div_le_one hXY).2 (le_add_of_nonneg_right hY.le))
      (div_le_div_of_nonneg_left hX.le hY (le_add_of_nonneg_left hX.le))) hB)

theorem d2sharp_radius_ratio {x s B r₀ r₁ : ℝ}
    (hx : 0 < x) (hB : 0 < B) (hs : 0 ≤ s)
    (h₀ : x/B ≤ r₀) (h₁ : r₁ ≤ B*s) :
    r₁/r₀ ≤ B^2*(s/x) := by
  have hh := div_le_div₀ (mul_nonneg hB.le hs) h₁ (div_pos hx hB) h₀
  refine hh.trans_eq ?_
  field_simp

/-- Both physical coefficient differences fit the sharp lapse moment. -/
theorem d2sharp_coefficient_weight {n x s W Cw B loss e L K r re du due γ γe : ℝ}
    (hn : 4 ≤ n) (hx : 0 < x) (hs : 0 < s) (hs1 : s ≤ 1) (hW : 0 < W)
    (hCw : 0 < Cw) (hB : 1 ≤ B) (he : e ∈ Icc (0 : ℝ) 1) :
    let a := 1-1/(2*n)
    let h := a+2
    let β := h/(2*n)
    let Y := W^(2*n-1)
    let X := fun s : ℝ => s^h
    W ≤ Cw*s^β →
    0 ≤ K → K ≤ B*Real.sqrt (s/x)*((X s+Y)/(X x+Y))^2 →
    s/B ≤ r → s/B ≤ re → |re| ≤ B*s →
    |re-r| ≤ B*e*s^(a+2-loss) →
    |du| ≤ B → |due-du| ≤ B*e*s^(2-loss) →
    0 ≤ γ → γ ≤ B*s^a/(X s+Y) →
    |γe-γ| ≤ B*e*s^(-loss)*|γ| →
    K*|(1-e)*((due/(2*re)+L*γe*re)-(du/(2*r)+L*γ*r))| ≤
      (B^5*(1+Cw^(2*n-1))+|L| *(2*B^4))*e*
        (x^(-(1/2 : ℝ))*(X s+Y)*s^(a+3/2-loss)/(X x+Y)^2) := by
  intro a h β Y X hw hK0 hK hr hre hreMax hRad hdu hduDiff hg hgCap hgDiff
  have ha : a ≤ 1 := sub_le_self _ (by positivity : 0 ≤ 1/(2*n))
  have ha' : -1 ≤ a := by
    dsimp [a]
    have h' : 1/(2*n) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    linarith
  have hY : 0 ≤ Y := Real.rpow_nonneg hW.le _
  let damp := x^(-(1/2 : ℝ))*(X s+Y)*s^(a+3/2-loss)/(X x+Y)^2
  have hi := retained_incoming_radius_coefficient hB hs hs1 ha he.1 hr hre hdu hRad hduDiff
  have hd := d2sharp_ingoing_damping (loss := loss) hn hx hs hs1 hW hCw hw
  have hd' : K*|due/(2*re)-du/(2*r)| ≤ B^5*(1+Cw^(2*n-1))*e*damp := by
    calc
      _ ≤ (B*Real.sqrt (s/x)*((X s+Y)/(X x+Y))^2)*(B^4*e*s^(a-loss)) :=
        mul_le_mul hK hi (abs_nonneg _) (hK0.trans hK)
      _ = (B^5*e)*(Real.sqrt (s/x)*((X s+Y)/(X x+Y))^2*s^(a-loss)) := by ring
      _ ≤ (B^5*e)*((1+Cw^(2*n-1))*damp) := mul_le_mul_of_nonneg_left hd (mul_nonneg (pow_nonneg (zero_le_one.trans hB) _) he.1)
      _ = _ := by ring
  have hg' : K*|γe*re-γ*r| ≤ (2*B^4)*e*damp := by
    have HH := retained_lapse_damped_kernel hx hs hs1 hY ha' he.1 hB
      (zero_le_one.trans hB) hreMax hRad hg hgCap hgDiff
      (hK.trans_eq (by ring))
    exact HH.trans_eq (by dsimp [damp,X,h]; ring)
  have he' : |1-e| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr he.2)]
    linarith only [he.1]
  calc
    _ ≤ K*(|due/(2*re)-du/(2*r)|+|L| *|γe*re-γ*r|) := by
      apply mul_le_mul_of_nonneg_left _ hK0
      rw [show due/(2*re)+L*γe*re-(du/(2*r)+L*γ*r) =
        (due/(2*re)-du/(2*r))+L*(γe*re-γ*r) by ring,abs_mul]
      refine ((mul_le_mul_of_nonneg_right he' (abs_nonneg _)).trans_eq (one_mul _)).trans ?_
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul])
    _ = K*|due/(2*re)-du/(2*r)|+|L| *(K*|γe*re-γ*r|) := by ring
    _ ≤ B^5*(1+Cw^(2*n-1))*e*damp+|L| *((2*B^4)*e*damp) :=
      add_le_add hd' (mul_le_mul_of_nonneg_left hg' (abs_nonneg _))
    _ = _ := by dsimp only [damp]; ring

end CriticalCollapse.Cond.FirstStripD2
