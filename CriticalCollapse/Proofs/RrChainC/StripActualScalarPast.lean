module

public import CriticalCollapse.Proofs.RrChainC.StripScalarPastData
public import CriticalCollapse.Proofs.RrChainC.StripScalarPastImprovement
public import CriticalCollapse.Proofs.RrChainC.StripSourceBound
public import CriticalCollapse.Proofs.RrChainC.StripA3ScalarAssembly

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set MeasureTheory Rrx294 DoubleNull

/-- Graph node STRIP2-B (STRIP2-CLOSE §§2.2–2.6): apply the corrected
A1/A2 improvement on the actual nondegenerate characteristic rectangle,
from its PDE, first-order trace data, and the zeroth-order geometry.
The same cutoff works for every upper endpoint V in the source strip. -/
theorem strip2B_actualScalarPastImprovement {n : ℕ} (hn : 4 ≤ n)
    {eta Λ K C CI CO M1 M2 m1 m2 : ℝ}
    (heta : 0 < eta) (heta1 : eta ≤ 1/(4*(n : ℝ)))
    (hK : 1 ≤ K) (hC : 0 ≤ C) (hCI : 0 ≤ CI) (hCO : 0 ≤ CO)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hm1 : 0 < m1) (hm2 : 0 < m2) :
    let x := (n : ℝ)⁻¹
    let a := 1-x/2
    let q := (n : ℝ)-1
    let rho := (6*x-x^2)/4
    let d1 := 2+x/2-x^2/8-2*eta
    let d2 := (5*x-x^2)/4-2*eta
    ∃ U0 > 0, U0 ≤ 1 ∧ ∀ {T U W V : ℝ}, 0 < T → T < U → U ≤ U0 → 0 < W →
      V ∈ Ioc (-W) 0 → W ≤ K*T^rho →
      ∀ {Ω r φ : ℝ × ℝ → ℝ},
        let Q := Icc (-U) (-T) ×ˢ Icc (-W) V
        let f := partialU Q (stripPsi (-T) (-W) φ)
        let g := partialV Q (stripPsi (-T) (-W) φ)
        IsDoubleNullSolution 2 Λ Q Ω r φ →
        (∀ t ∈ Icc (-W) V, (∫ s in -U..-T, |s|^a*f (s,t)^2) ≤ M2*U^d2) →
        ((∫ s in -U..-T, ∫ t in -W..V, |s|⁻¹ * g (s,t)^2) ≤ M1*U^d1) →
        (∀ s ∈ Icc (-U) (-T), |partialU Q φ (s,-W)| ≤ CI*|s|^(-1 : ℝ)) →
        (∀ v ∈ Icc (-W) V,
          |partialV Q φ (-T,v)| ≤ CO*(T^(a+1)+|v|^q*T^(-(1/2 : ℝ)))) →
        (∀ p ∈ Q, |p.1|/4 ≤ r p ∧ |r p-|p.1|/2| ≤ C*|p.1|^(a+2) ∧
          |partialU Q r p+1/2| ≤ C*|p.1|^(a+1) ∧
          |partialV Q r p| ≤ C*(|p.1|^(a+2)+|p.2|^(2*q+1))) →
        ((∫ t in -W..V, g (-U,t)^2) +
          (∫ s in -U..-T, ∫ t in -W..V, |s|⁻¹ * g (s,t)^2) ≤ m1*U^d1) ∧
        ((∫ s in -U..-T, |s|^a*f (s,V)^2) ≤ m2*U^d2) := by
  intro x a q rho d1 d2
  let H := CI+CO*(K+K^(q+1))/2
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hK0 : 0 ≤ K := by linarith
  have HP := strip2B_scalarSourcePowers hn heta heta1
  change 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ q ∧ 0 ≤ rho ∧ rho ≤ a+1 ∧ 0 ≤ a+3-2*rho ∧
    0 ≤ rho+a-1 ∧ rho*(q+1) = (a+2)/2 ∧
    d1 < 2*a+2-rho ∧ d1 < 3*a+3-rho ∧ d1 < d2+a+3-rho ∧
    d1 < d1+2*a+2 ∧ d2 < (d1+d2+rho+a-1)/2 at HP
  rcases HP with ⟨ha,_,hq,hrho,_,_,_,hbalance,_,_,_,_,_⟩
  obtain ⟨U0,hU0,hU01,HU0⟩ := strip2B_scalarPastImprovement hn heta heta1 hK
    (show 0 ≤ 16*C^2*H^2 by positivity) (show 0 ≤ 128*C^2*CO^2 by positivity)
    (show 0 ≤ 16*C^2 by positivity) (show 0 ≤ 64*C^2 by positivity) hM1 hM2 hm1 hm2
  refine ⟨U0,hU0,hU01,?_⟩
  intro T U W V hT hTU hU hW hV hwidth Ω r φ Q f g hsol hA hD hN hOut hgeo
  have ht := neg_neg_of_pos hT
  let φa := stripPhiA (-T) (-W) φ
  let ψ := stripPsi (-T) (-W) φ
  let G := stripScalarSource Q r φ φa
  have hr (p : ℝ × ℝ) (hp : p ∈ Q) : 0 < r p :=
    (div_pos (abs_pos.mpr (hp.1.2.trans_lt ht).ne) (by norm_num)).trans_le (hgeo p hp).1
  obtain ⟨hψ,hleft,hbottom,hode⟩ := strip2B_scalarPastEquation (neg_lt_neg hTU) ht hV.1 hsol hr
  have hφ := hsol.2.2.2.2.1
  have haReg := (strip2B_approximateScalarPast (neg_lt_neg hTU) ht hV.1 hφ).1
  have hr2 : ContDiffOn ℝ 2 r Q := hsol.2.2.2.1.of_le (by norm_num)
  have hQ := hsol.2.1
  have hru := (contDiffOn_partialU (n := 1) hr2 hQ).continuousOn
  have hrv := (contDiffOn_partialV (n := 1) hr2 hQ).continuousOn
  have hf := (contDiffOn_partialU (n := 1) hψ hQ).continuousOn
  have hg := (contDiffOn_partialV (n := 1) hψ hQ).continuousOn
  have hau := (contDiffOn_partialU (n := 1) haReg hQ).continuousOn
  have hav := (contDiffOn_partialV (n := 1) haReg hQ).continuousOn
  have hrne : ∀ p ∈ Q, 2*r p ≠ 0 := fun p hp => mul_ne_zero (by norm_num) (hr p hp).ne'
  have hqU : ContinuousOn (fun p => partialU Q r p/(2*r p)) Q :=
    hru.div (continuousOn_const.mul hr2.continuousOn) hrne
  have hqV : ContinuousOn (fun p => partialV Q r p/(2*r p)) Q :=
    hrv.div (continuousOn_const.mul hr2.continuousOn) hrne
  have hInv : ContinuousOn (fun p : ℝ × ℝ => (2*|p.1|)⁻¹) Q :=
    (continuousOn_const.mul continuous_fst.abs.continuousOn).inv₀
      (fun p hp => mul_ne_zero (by norm_num) (abs_pos.mpr (hp.1.2.trans_lt ht).ne).ne')
  have hGc : ContinuousOn G Q := ((((hqU.add hInv).neg.mul hg).sub (hqV.mul hf)).sub
    ((hqU.add hInv).mul hav)).sub (hqV.mul hau)
  have happrox := strip2B_approximateScalarPastBounds ⟨hV.1.le,hV.2⟩ hV.1 hT hTU
    (hTU.le.trans (hU.trans hU01)) hW ha hq hrho hK0 hCO hbalance hwidth hφ hN hOut
  refine HU0 hT hTU.le hU hW ⟨hV.1.le,hV.2⟩ hwidth hQ hψ Subset.rfl hGc hleft hbottom hode hA hD ?_
  intro p hp
  let x := |p.1|
  let y := |p.2|
  let B := x^(a+2)+W^(2*q+1)
  let v := partialV Q (stripPhiA (-T) (-W) φ) p
  let w := partialU Q (stripPhiA (-T) (-W) φ) p
  have hx : 0 < x := abs_pos.mpr (hp.1.2.trans_lt ht).ne
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨hR,hR0,hRu,hRv⟩ := hgeo p hp
  have hyW : y ≤ W := by
    dsimp [y]
    rw [abs_of_nonpos (hp.2.2.trans hV.2)]
    linarith only [hp.2.1]
  have hyPower : y^(2*q+1) ≤ W^(2*q+1) :=
    Real.rpow_le_rpow (abs_nonneg p.2) hyW (by linarith)
  have hRv' : |partialV Q r p| ≤ C*B :=
    hRv.trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl (x^(a+2))) hyPower) hC)
  have hs := strip2B_scalarSourceBound (φ := φ) (φa := stripPhiA (-T) (-W) φ)
    hx hR hC hR0 hRu
  change |G p| ≤ 4*C*x^a*(|g p|+|v|) +
    (2*|partialV Q r p|/x)*(|f p|+|w|) at hs
  have hcoef : 2*|partialV Q r p|/x ≤ 2*(C*B)/x :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hRv' (by norm_num)) hx.le
  have hs := hs.trans (add_le_add (le_refl (4*C*x^a*(|g p|+|v|)))
    (mul_le_mul_of_nonneg_right hcoef (by positivity)))
  have hwBound : |w| ≤ H/x := by
    simpa only [H,Real.rpow_neg_one,div_eq_mul_inv] using (happrox p hp).1
  have hfours := strip2B_sourceSquareRows hx (show 0 ≤ 4*C*x^a by positivity)
    (mul_nonneg hC hB) hH hs hwBound
  have hvSquare := strip2B_A3OutgoingSquareOfBound (g := v) hT hx (abs_nonneg p.2) hCO (happrox p hp).2
  have hreplace := add_le_add
    (add_le_add
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl ((g p)^2)) hvSquare)
        (show 0 ≤ 4*x*(4*C*x^a)^2 by positivity))
      (le_refl (16*(C*B)^2/x*f p^2)))
    (le_refl (16*(C*B)^2*H^2/x^3))
  refine hfours.trans (hreplace.trans_eq ?_)
  change _ = 16*C^2*H^2*(x^(-3 : ℝ)*(x^(a+2)+W^(2*q+1))^2) +
    128*C^2*CO^2*(x^(2*a)*(T^(2*a+3)+y^(2*q))) +
    16*C^2*((x^(a+2)+W^(2*q+1))^2/x*f p^2) + 64*C^2*(x^(2*a+1)*g p^2)
  have hpa : (x^a)^2 = x^(2*a) := by
    rw [← Real.rpow_mul_natCast hx.le]
    congr 1; ring
  have hpb : x^(2*a+1) = x^(2*a)*x := by rw [Real.rpow_add hx,Real.rpow_one]
  have hpc : x^(-3 : ℝ) = (x^3)⁻¹ := by rw [Real.rpow_neg hx.le,Real.rpow_ofNat]
  simp only [mul_pow, hpa, hpb, hpc, Real.rpow_neg_one]
  dsimp only [B]
  field_simp
  ring

end CriticalCollapse.RrChainC
