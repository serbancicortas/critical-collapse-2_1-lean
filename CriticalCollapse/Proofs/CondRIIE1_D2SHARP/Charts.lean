module

public import CriticalCollapse.Proofs.MiscBGB.FirstStripEpsilonChart
public import CriticalCollapse.Proofs.RrChainC.FirstStripObjects
public import CriticalCollapse.Proofs.EpsChainB.Bootstrap
public import CriticalCollapse.Proofs.O2Chain.ChartConversion

@[expose] public section

namespace CriticalCollapse.Cond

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

end CriticalCollapse.Cond
