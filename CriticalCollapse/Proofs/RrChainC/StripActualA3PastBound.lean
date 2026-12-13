module

public import CriticalCollapse.Proofs.RrChainC.StripA3PastForcing
public import CriticalCollapse.Proofs.RrChainC.StripA3PastIntegral
public import CriticalCollapse.Proofs.RrChainC.StripActualA3PastScalar

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294 DoubleNull

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.7): the complete actual
logarithmic lapse error bound on a closed bootstrap rectangle, from
its source coefficient, energy, incoming datum and first-order outgoing
data bounds. The PDE supplies the integral equation, all regularity,
and the zero outgoing error. The background energy exponent a and perturbed gamma exponent b
remain independent. All eight forcing powers are retained;
no A3 improvement, continuation, or existence claim is assumed here.
This is the analytic improvement step, not the complete graph node. -/
theorem strip2B_actualA3PastBound {T U W V Λ a b q rho z K C C0 C1 C2 M1 M2 M3 d1 d2 : ℝ}
    (hV0 : V ∈ Ioc (-W) 0) (hT : 0 < T) (hTU : T < U) (hU1 : U ≤ 1) (hW : 0 < W)
    (hΛ : Λ ≤ 0) (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 ≤ b) (hq : 0 ≤ q)
    (hrho : 0 < rho) (hz : 0 < z)
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hC0 : 0 ≤ C0) (hC1 : 0 ≤ C1) (hC2 : 0 ≤ C2)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hbalance : rho*(q+1) = (a+2)/2) (hwidth : W ≤ K*T^rho)
    {Ω r φ : ℝ × ℝ → ℝ} {gEnd : ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 Λ (Icc (-U) (-T) ×ˢ Icc (-W) V) Ω r φ)
    (hrV : ∀ p ∈ Icc (-U) (-T) ×ˢ Icc (-W) V, 0 < partialV (Icc (-U) (-T) ×ˢ Icc (-W) V) r p)
    (hGp : ∀ v ∈ Icc (-W) V, 0 < gEnd v)
    (hdata : ∀ v ∈ Icc (-W) V,
      Ω (-T,v)/partialV (Icc (-U) (-T) ×ˢ Icc (-W) V) r (-T,v) = gEnd v)
    (hA : ∀ t ∈ Icc (-W) V,
      (∫ s in -U..-T, |s|^a*(partialU (Icc (-U) (-T) ×ˢ Icc (-W) V)
        (stripPsi (-T) (-W) φ) (s,t))^2) ≤ M2*U^d2)
    (hD : (∫ s in -U..-T, ∫ t in -W..V, |s|^(-1 : ℝ)*
      (partialV (Icc (-U) (-T) ×ˢ Icc (-W) V) (stripPsi (-T) (-W) φ) (s,t))^2) ≤ M1*U^d1)
    (hN : ∀ s ∈ Icc (-U) (-T),
      |partialU (Icc (-U) (-T) ×ˢ Icc (-W) V) φ (s,-W)| ≤ C1*|s|^(-1 : ℝ))
    (hOut : ∀ v ∈ Icc (-W) V,
      |partialV (Icc (-U) (-T) ×ˢ Icc (-W) V) φ (-T,v)| ≤
        C2*(T^(a+1)+|v|^q*T^(-(1/2 : ℝ)))) :
    let D := Icc (-U) (-T) ×ˢ Icc (-W) V
    let gamma := fun p => Ω p/partialV D r p
    let ga := stripGammaA Λ b (-T) gEnd
    let e := fun p => Real.log (gamma p/ga p)
    (∀ p ∈ D, gamma p ≤ C*|p.1|^(-2 : ℝ) ∧ ga p ≤ C*|p.1|^(-2 : ℝ) ∧
      |r p-|p.1|/2| ≤ C*|p.1|^(a+2) ∧ |Ω p| ≤ C*|p.1|^a ∧
      |e p| ≤ 1 ∧ |e p| ≤ M3*|p.1|^z) →
    (∀ s ∈ Icc (-U) (-T), |e (s,-W)| ≤ C0*|s|^rho) →
    |e (-U,V)| ≤
      C0*U^rho + (|Λ| *C/4)*C0/rho*U^rho + |Λ| *C^2/(a+1)*U^(a+1) +
      (|Λ| *C/4)*M3^2/z*U^(2*z) + (|Λ|/2)*C*K/(a+1)*U^(rho+a+1) +
      Real.sqrt (K*M1*M2)*U^((d1+d2+rho+1-a)/2) +
      Real.sqrt ((2*C2^2)*M2/a*(K^2+K^(2*q+2)))*U^(d2/2+1) +
      Real.sqrt ((C1+C2*(K+K^(q+1))/2)^2*(2*K/rho)*M1)*U^(d1/2+rho/4) +
      2*(C1+C2*(K+K^(q+1))/2)*C2*(K+K^(q+1))*U^((a+1)/2) := by
  intro D gamma ga e hsource hdatum
  have hV : V ∈ Icc (-W) 0 := ⟨hV0.1.le,hV0.2⟩
  have hTop : V ∈ Icc (-W) V := ⟨hV0.1.le,le_rfl⟩
  have hTUlt : T < U := hTU
  have hab : -U ≤ -T := neg_le_neg hTU.le
  have hN0 : -W ∈ Icc (-W) V := ⟨le_rfl,hV0.1.le⟩
  have hmap (w : ℝ) (hw : w ∈ Icc (-W) V) : ∀ s ∈ Icc (-U) (-T), (s,w) ∈ D :=
    fun s hs => ⟨hs,hw⟩
  have hrv : ContDiffOn ℝ 1 (partialV D r) D :=
    contDiffOn_partialV (hsol.2.2.2.1.of_le (by norm_num)) hsol.2.1
  have hgamma : ContinuousOn gamma D := hsol.2.2.1.continuousOn.div hrv.continuousOn
    (fun p hp => (hrV p hp).ne')
  have hgp : ∀ p ∈ D, 0 < gamma p := fun p hp =>
    div_pos (hsol.2.2.2.2.2.1 p hp) (hrV p hp)
  have hga (w : ℝ) (hw : w ∈ Icc (-W) V) :
      ContinuousOn (fun s => ga (s,w)) (Icc (-U) (-T)) := by
    intro s hs
    exact ((approximateSolutionStrip_gammaODE (Λ := Λ) hb hs.2
      (neg_neg_of_pos hT) (hGp w hw)).continuousWithinAt).mono
        (show Icc (-U) (-T) ⊆ Iio (0 : ℝ) from fun _ ht => ht.2.trans_lt (neg_neg_of_pos hT))
  have hgap (w : ℝ) (hw : w ∈ Icc (-W) V) : ∀ s ∈ Icc (-U) (-T), 0 < ga (s,w) :=
    fun s hs => (approximateSolutionStrip_gamma_pos (Λ := Λ) hb hs.2
      (neg_neg_of_pos hT) (hGp w hw)).2
  have he (w : ℝ) (hw : w ∈ Icc (-W) V) :
      ContinuousOn (fun s => e (s,w)) (Icc (-U) (-T)) :=
    ((hgamma.comp (continuous_id.prodMk continuous_const).continuousOn (hmap w hw)).div
      (hga w hw) (fun s hs => (hgap w hw s hs).ne')).log
        (fun s hs => (div_pos (hgp _ (hmap w hw s hs)) (hgap w hw s hs)).ne')
  let k := fun p : ℝ × ℝ => (|Λ|/4)*|p.1| *ga p
  have hk (w : ℝ) (hw : w ∈ Icc (-W) V) :
      ContinuousOn (fun s => k (s,w)) (Icc (-U) (-T)) :=
    (continuous_abs.continuousOn.const_mul _).mul (hga w hw)
  have hkp (w : ℝ) (hw : w ∈ Icc (-W) V) : ∀ s ∈ Icc (-U) (-T),
      0 ≤ k (s,w) ∧ k (s,w) ≤ (|Λ| *C/4)/|s| := by
    intro s hs
    have hS : 0 < |s| := abs_pos.mpr (hs.2.trans_lt (neg_neg_of_pos hT)).ne
    refine ⟨mul_nonneg (by dsimp [k]; positivity) (hgap w hw s hs).le,?_⟩
    calc
      _ ≤ (|Λ|/4)*|s| *(C*|s|^(-2 : ℝ)) := mul_le_mul_of_nonneg_left
        (hsource _ (hmap w hw s hs)).2.1 (by positivity)
      _ = _ := by
        rw [Real.rpow_neg hS.le,Real.rpow_two]
        field_simp
  have hphiU : ContinuousOn (partialU D φ) D :=
    (contDiffOn_partialU (n := 1) hsol.2.2.2.2.1 hsol.2.1).continuousOn
  have hphiV : ContinuousOn (partialV D φ) D :=
    (contDiffOn_partialV (n := 1) hsol.2.2.2.2.1 hsol.2.1).continuousOn
  have hchart : D = Icc (-U) (-T) ×ˢ Icc (-W) V := rfl
  have hforcing := strip2B_A3PastForcingIntegral (Λ := Λ) hT hTU.le hV (by linarith : -1 < a)
    hrho hz hK hC (show 0 ≤ |Λ| *C/4 by positivity) hC0 hwidth
    (hk V hTop) (hk (-W) hN0) (he V hTop) (he (-W) hN0)
    (hgamma.comp (continuous_id.prodMk continuous_const).continuousOn (hmap V hTop))
    (hgamma.comp (continuous_id.prodMk continuous_const).continuousOn (hmap (-W) hN0))
    (hsol.2.2.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn (hmap V hTop))
    (hsol.2.2.2.1.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn (hmap (-W) hN0))
    (hsol.2.2.1.continuousOn.mono (by rw [← hchart]))
    (hphiU.mono (by rw [← hchart])) (hphiV.mono (by rw [← hchart]))
    (hkp V hTop) (hkp (-W) hN0) hdatum
    (fun s hs => (hsource _ (hmap V hTop s hs)).2.2.2.2)
    (fun s hs => (hsource _ (hmap (-W) hN0 s hs)).2.2.2.2)
    (fun s hs => ⟨(hgp _ (hmap V hTop s hs)).le,(hsource _ (hmap V hTop s hs)).1⟩)
    (fun s hs => ⟨(hgp _ (hmap (-W) hN0 s hs)).le,(hsource _ (hmap (-W) hN0 s hs)).1⟩)
    (fun s hs => (hsource _ (hmap V hTop s hs)).2.2.1)
    (fun s hs => (hsource _ (hmap (-W) hN0 s hs)).2.2.1)
    (fun p hp => (hsource p (by simpa only [hchart] using hp)).2.2.2.1)
  have hscalar := strip2B_actualA3PastScalarProduct hV0 hT hTU hU1 hW ha ha1 hq hrho
    hK hC1 hC2 hM1 hM2 hbalance hwidth hsol hA hD hN hOut
  have hshape : {p : ℝ × ℝ | -U ≤ p.1 ∧ p.1 ≤ -T ∧ -W ≤ p.2 ∧ p.2 ≤ V} = D := by
    ext p
    simp only [D,mem_ofPred_eq,mem_prod,mem_Icc]
    tauto
  have hint := strip2B_actualA3PastIntegral (uIn := -U) (uEnd := -T) (VEnd := -W) (VTop := V)
    hb hΛ (neg_lt_neg hTUlt) (neg_neg_of_pos hT) hV0.1
    (by simpa only [hshape] using hsol) (by simpa only [hshape] using hrV) hGp
    (by simpa only [hshape] using hdata) (-U,V)
    (by simpa only [hshape] using hmap V hTop (-U) ⟨le_rfl,hab⟩)
  simp only [hshape] at hint
  have hFmatch : (∫ s in -U..-T,
      |(k (s,V)-k (s,-W))*e (s,-W) +
        (|Λ|/2)*(gamma (s,V)*(r (s,V)-|s|/2)-gamma (s,-W)*(r (s,-W)-|s|/2)) +
        (k (s,V)*(Real.exp (e (s,V))-1-e (s,V))-
          k (s,-W)*(Real.exp (e (s,-W))-1-e (s,-W))) +
        (∫ t in -W..V, Λ/2*Ω (s,t)-partialU D φ (s,t)*partialV D φ (s,t))|) =
      (∫ s in -U..-T,
        |(k (s,V)-k (s,-W))*e (s,-W) +
          (|Λ|/2)*(gamma (s,V)*(r (s,V)-|s|/2)-gamma (s,-W)*(r (s,-W)-|s|/2)) +
          (|Λ|/4)*|s| *(ga (s,V)*(Real.exp (e (s,V))-1-e (s,V))-
            ga (s,-W)*(Real.exp (e (s,-W))-1-e (s,-W))) +
          (∫ t in -W..V, Λ/2*Ω (s,t)-partialU D φ (s,t)*partialV D φ (s,t))|) := by
    apply intervalIntegral.integral_congr
    intro s _
    dsimp [k]
    congr 1
    ring
  simp only [Function.comp_apply,id_eq] at hforcing
  rw [hFmatch] at hforcing
  have hdiff := hint.trans hforcing
  change |e (-U,V)-e (-U,-W)| ≤ _ at hdiff
  have hdatum0 := hdatum (-U) ⟨le_rfl,hab⟩
  rw [abs_neg,abs_of_pos (hT.trans_le hTU.le)] at hdatum0
  have headd : |e (-U,V)| ≤ |e (-U,-W)|+|e (-U,V)-e (-U,-W)| := by
    calc
      _ = |e (-U,-W)+(e (-U,V)-e (-U,-W))| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  have hh := headd.trans (add_le_add hdatum0 hdiff)
  linarith only [hh,hscalar]

end CriticalCollapse.RrChainC
