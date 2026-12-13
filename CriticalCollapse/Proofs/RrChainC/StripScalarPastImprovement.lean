module

public import CriticalCollapse.Proofs.RrChainC.StripScalarPastEnergy
public import CriticalCollapse.Proofs.RrChainC.StripScalarPastForcing
public import CriticalCollapse.Proofs.RrChainC.StripScalarSourceCutoff
public import CriticalCollapse.Proofs.RrChainC.StripMixedUniform

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory DoubleNull

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.5–2.6): the local A1/A2
energy argument converts a bound on the scalar forcing square to the
two improved energies. The upper endpoint V can be below zero, and
the powers use a bound W on the width of the entire source strip. -/
theorem strip2B_scalarPastFromForcing {D : Set (ℝ × ℝ)}
    {T U W V a rho K M1 M2 B d1 d2 : ℝ} {ψ G : ℝ × ℝ → ℝ}
    (hT : 0 < T) (hTU : T ≤ U) (hV : V ∈ Icc (-W) 0) (ha : a ≤ 1)
    (hK : 0 ≤ K) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hB : 0 ≤ B)
    (hexp : 0 ≤ rho+a-1) (hwidth : W ≤ K*T^rho)
    (hDs : UniqueDiffOn ℝ D) (hψ : ContDiffOn ℝ 2 ψ D)
    (hsub : Icc (-U) (-T) ×ˢ Icc (-W) V ⊆ D)
    (hGc : ContinuousOn G (Icc (-U) (-T) ×ˢ Icc (-W) V))
    (hleft : ∀ t ∈ Icc (-W) V, ψ (-T,t) = 0)
    (hbottom : ∀ s ∈ Icc (-U) (-T), ψ (s,-W) = 0)
    (hode : ∀ p ∈ Icc (-U) (-T) ×ˢ Icc (-W) V,
      partialU D (partialV D ψ) p = partialV D ψ p/(2*|p.1|) + G p) :
    let f := partialU D ψ
    let g := partialV D ψ
    (∀ t ∈ Icc (-W) V, (∫ s in -U..-T, |s|^a*f (s,t)^2) ≤ M2*U^d2) →
    ((∫ s in -U..-T, ∫ t in -W..V, |s|⁻¹*g (s,t)^2) ≤ M1*U^d1) →
    ((∫ s in -U..-T, ∫ t in -W..V, |s| * G (s,t)^2) ≤ B*U^d1) →
    ((∫ t in -W..V, g (-U,t)^2) +
        (∫ s in -U..-T, ∫ t in -W..V, |s|⁻¹*g (s,t)^2) ≤ 4*B*U^d1) ∧
    ((∫ s in -U..-T, |s|^a*f (s,V)^2) ≤
      (Real.sqrt (K*M1*M2)+2*Real.sqrt (K*B*M2))*U^((d1+d2+rho+a-1)/2)) := by
  intro f g hA hD hforcing
  have hu := neg_le_neg hTU
  have ht := neg_neg_of_pos hT
  let S := Icc (-U) (-T) ×ˢ Icc (-W) V
  have hf : ContinuousOn f S := (contDiffOn_partialU (n := 1) hψ hDs).continuousOn.mono hsub
  have hg : ContinuousOn g S := (contDiffOn_partialV (n := 1) hψ hDs).continuousOn.mono hsub
  have hc (p : ℝ) : ContinuousOn (fun z : ℝ × ℝ => |z.1|^p) S :=
    continuous_fst.abs.continuousOn.rpow_const (fun z hz =>
      Or.inl (abs_pos.mpr (hz.1.2.trans_lt ht).ne).ne')
  have he := strip2B_scalarPastEnergy (a := a) hu ht hV.1 hDs hψ hsub hGc hleft hbottom hode
  change ((∫ t in -W..V, g (-U,t)^2) +
      (∫ s in -U..-T, ∫ t in -W..V, |s|⁻¹*g (s,t)^2) ≤
        4*(∫ s in -U..-T, ∫ t in -W..V, |s| * G (s,t)^2)) ∧
    ((∫ s in -U..-T, |s|^a*f (s,V)^2) =
      ∫ s in -U..-T, ∫ t in -W..V,
        (|s|^(a-1)*f (s,t)*g (s,t)+2*|s|^a*f (s,t)*G (s,t))) at he
  refine ⟨he.1.trans ((mul_le_mul_of_nonneg_left hforcing (by norm_num)).trans_eq (by ring)),?_⟩
  have hlen : 0 ≤ V-(-W) := sub_nonneg.mpr hV.1
  have hwidth' : V-(-W) ≤ K*T^rho :=
    (show V-(-W) ≤ W by linarith only [hV.2]).trans hwidth
  have hexp' : 0 ≤ rho+(a-1) := by linarith
  have hmixed (M : ℝ) (hM : 0 ≤ M) :=
    strip2B_mixedWidthPowers (s := a-1) (d1 := d1) (d2 := d2)
      hT hTU hlen hK hM hM2 hexp' hwidth'
  have hpower : (d1+d2+rho+(a-1))/2 = (d1+d2+rho+a-1)/2 := by ring
  have hDp : (∫ s in -U..-T, ∫ t in -W..V, |s|^(-1 : ℝ)*g (s,t)^2) ≤ M1*U^d1 := by
    simpa only [Real.rpow_neg_one] using hD
  have hmix := strip2B_A2MixedTerm hu ht hV.1 ha hf hg hA hDp
  rw [abs_neg,abs_of_pos hT] at hmix
  have hmix := hmix.trans (by simpa only [hpower] using hmixed M1 hM1)
  have hslice := strip2B_integratedSliceEnergy hu ht hV.1 hf hA
  have hforcingA : (∫ s in -U..-T, ∫ t in -W..V, |s|^a*G (s,t)^2) ≤
      T^(a-1)*(B*U^d1) := by
    have h := strip2B_terminalWeightedIntegralComparison (p := 1) (beta := a-1)
      hu ht hV.1 (by linarith) hGc
    rw [show 1+(a-1) = a by ring,abs_neg,abs_of_pos hT] at h
    simp only [Real.rpow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_left hforcing (by positivity))
  have hCS := strip2B_powerCauchySchwarz (p := a/2) (q := a/2)
    hu ht hV.1 hf hGc
  rw [show a/2+a/2 = a by ring,show 2*(a/2) = a by ring] at hCS
  have hGmix := (hCS.trans (mul_le_mul (Real.sqrt_le_sqrt hslice)
    (Real.sqrt_le_sqrt hforcingA) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).trans
    (by simpa only [hpower] using hmixed B hB)
  rw [he.2]
  have habs (p : ℝ) (x y : ℝ × ℝ → ℝ) (hx : ContinuousOn x S) (hy : ContinuousOn y S) :
      ContinuousOn (fun z => |z.1|^p * |x z| * |y z|) S :=
    ((hc p).mul hx.abs).mul hy.abs
  have hmajor := strip2B_integralRectangle_le hu hV.1
    ((((hc (a-1)).mul hf).mul hg).add ((((hc a).const_mul 2).mul hf).mul hGc))
    ((habs (a-1) f g hf hg).add ((habs a f G hf hGc).const_mul 2))
    (fun p _ => by
      have hup (x y : ℝ) : x*y ≤ |x| * |y| := by rw [← abs_mul]; exact le_abs_self _
      have h1 := mul_le_mul_of_nonneg_left (hup (f p) (g p))
        (Real.rpow_nonneg (abs_nonneg p.1) (a-1))
      have h2 := mul_le_mul_of_nonneg_left (hup (f p) (G p))
        (show 0 ≤ 2*|p.1|^a by positivity)
      calc
        _ = |p.1|^(a-1)*(f p*g p)+(2*|p.1|^a)*(f p*G p) := by simp only [Pi.add_apply, Pi.mul_apply]; ring
        _ ≤ _ := by exact (add_le_add h1 h2).trans_eq (by simp only [Pi.add_apply]; ring))
  have hsum := strip2B_integralRectangle_add hu hV.1 (habs (a-1) f g hf hg)
    ((habs a f G hf hGc).const_mul 2)
  rw [hsum] at hmajor
  simp only [intervalIntegral.integral_const_mul] at hmajor
  refine hmajor.trans ?_
  exact (add_le_add hmix (mul_le_mul_of_nonneg_left hGmix (by norm_num))).trans_eq (by ring)

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.5–2.8): under the four
pointwise scalar source estimates, both normalized energies improve
uniformly on every available characteristic rectangle. The constants
in the pointwise estimates and the target fractions precede the
cutoff. The endpoint V may vary all the way down to the seam. -/
theorem strip2B_scalarPastImprovement {n : ℕ} (hn : 4 ≤ n)
    {eta K KF KP KI KO M1 M2 m1 m2 : ℝ}
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ)))
    (hK : 1 ≤ K) (hKF : 0 ≤ KF) (hKP : 0 ≤ KP) (hKI : 0 ≤ KI) (hKO : 0 ≤ KO)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hm1 : 0 < m1) (hm2 : 0 < m2) :
    let x := (n : ℝ)⁻¹
    let a := 1-x/2
    let q := 2*((n : ℝ)-1)
    let rho := (6*x-x^2)/4
    let d1 := 2+x/2-x^2/8-2*eta
    let d2 := (5*x-x^2)/4-2*eta
    ∃ U0 > 0, U0 ≤ 1 ∧ ∀ {T U W V : ℝ}, 0 < T → T ≤ U → U ≤ U0 → 0 < W →
      V ∈ Icc (-W) 0 → W ≤ K*T^rho →
      ∀ {D : Set (ℝ × ℝ)} {ψ G : ℝ × ℝ → ℝ},
        let S := Icc (-U) (-T) ×ˢ Icc (-W) V
        let f := partialU D ψ
        let g := partialV D ψ
        UniqueDiffOn ℝ D → ContDiffOn ℝ 2 ψ D → S ⊆ D → ContinuousOn G S →
        (∀ t ∈ Icc (-W) V, ψ (-T,t) = 0) →
        (∀ s ∈ Icc (-U) (-T), ψ (s,-W) = 0) →
        (∀ p ∈ S, partialU D g p = g p/(2*|p.1|) + G p) →
        (∀ t ∈ Icc (-W) V, (∫ s in -U..-T, |s|^a*f (s,t)^2) ≤ M2*U^d2) →
        ((∫ s in -U..-T, ∫ t in -W..V, |s|⁻¹*g (s,t)^2) ≤ M1*U^d1) →
        (∀ p ∈ S, |p.1| * G p^2 ≤
          KF*(|p.1|^(-3 : ℝ)*(|p.1|^(a+2)+W^(q+1))^2) +
          KP*(|p.1|^(2*a)*(T^(2*a+3)+|p.2|^q)) +
          KI*((|p.1|^(a+2)+W^(q+1))^2/|p.1| *f p^2) +
          KO*(|p.1|^(2*a+1)*g p^2)) →
        ((∫ t in -W..V, g (-U,t)^2) +
          (∫ s in -U..-T, ∫ t in -W..V, |s|⁻¹*g (s,t)^2) ≤ m1*U^d1) ∧
        ((∫ s in -U..-T, |s|^a*f (s,V)^2) ≤ m2*U^d2) := by
  intro x a q rho d1 d2
  have HP := strip2B_scalarSourcePowers hn heta heta1
  change 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ (n : ℝ)-1 ∧ 0 ≤ rho ∧ rho ≤ a+1 ∧ 0 ≤ a+3-2*rho ∧
    0 ≤ rho+a-1 ∧ rho*((n : ℝ)-1+1) = (a+2)/2 ∧
    d1 < 2*a+2-rho ∧ d1 < 3*a+3-rho ∧ d1 < d2+a+3-rho ∧
    d1 < d1+2*a+2 ∧ d2 < (d1+d2+rho+a-1)/2 at HP
  rcases HP with ⟨ha,ha1,hq,hrho,hrhoa,hbeta,hexp,hbalance,_,_,_,_,_⟩
  have hq0 : 0 ≤ q := by dsimp [q]; linarith
  have hbalance' : rho*(q+2) = a+2 := by dsimp [q]; nlinarith only [hbalance]
  let coeff : Fin 4 → ℝ :=
    ![KF*(K+K^(2*(q+1)+1)),KP*(K+K^(q+1)),KI*(K*(1+K^(q+1))^2)*M2,KO*M1]
  let L := Real.sqrt (K*M1*M2)+2*Real.sqrt (K*(m1/4)*M2)
  obtain ⟨U0,hU0,hU01,HU0⟩ := strip2B_scalarSourceCutoff hn heta heta1 coeff L hm1 hm2
  refine ⟨U0,hU0,hU01,?_⟩
  intro T U W V hT hTU hU hW hV hwidth D ψ G S f g hDiff hψ hS hG hleft hbottom hode
    hA hD hsource
  have hUp := hT.trans_le hTU
  have hCut := HU0 U ⟨hUp.le,hU⟩ hUp
  change (coeff 0*U^(2*a+2-rho) + coeff 1*U^(3*a+3-rho) +
      coeff 2*U^(d2+a+3-rho) + coeff 3*U^(d1+2*a+2) ≤ (m1/4)*U^d1) ∧
    (L*U^((d1+d2+rho+a-1)/2) ≤ m2*U^d2) at hCut
  have hf := (contDiffOn_partialU (n := 1) hψ hDiff).continuousOn.mono hS
  have hg := (contDiffOn_partialV (n := 1) hψ hDiff).continuousOn.mono hS
  have hDp : (∫ s in -U..-T, ∫ t in -W..V, |s|^(-1 : ℝ)*g (s,t)^2) ≤ M1*U^d1 := by
    simpa only [Real.rpow_neg_one] using hD
  have hF := strip2B_scalarPastForcingIntegral hV hT hTU (hU.trans hU01) hW
    ha hq0 hrho hrhoa hbeta hbalance' hK hKF hKP hKI hKO hM2 hwidth hf hg hG hA hDp hsource
  have hforcing : (∫ s in -U..-T, ∫ t in -W..V, |s| * G (s,t)^2) ≤ (m1/4)*U^d1 :=
    hF.trans (by simpa only [coeff,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val] using hCut.1)
  have H := strip2B_scalarPastFromForcing hT hTU hV ha1 (by linarith) hM1 hM2
    (show 0 ≤ m1/4 by positivity) hexp hwidth hDiff hψ hS hG hleft hbottom hode hA hD hforcing
  exact ⟨H.1.trans_eq (by ring),H.2.trans hCut.2⟩

end CriticalCollapse.RrChainC
