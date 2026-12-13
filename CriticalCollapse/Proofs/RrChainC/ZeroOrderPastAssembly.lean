module

public import CriticalCollapse.Proofs.RrChainC.ZeroOrderPastTransport

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set DoubleNull

/-- Graph node STRIP2-Z0 (STRIP2-CLOSE §2.3): the five actual radius
and coefficient conclusions on the available part of a bootstrap segment. This analytic helper
derives both radius transports from incoming-edge data, the actual PDE,
the approximate coefficients and H3/H4 smallness. No field or derivative above VTop is used. Its numerical input
bounds are not presented as fragments named after full predecessor nodes. -/
theorem strip2Z0_pastBootstrapSegment {D : Set (ℝ × ℝ)}
    {Omega r phi : ℝ × ℝ → ℝ} {gammaA rvA : ℝ → ℝ}
    {Λ u U VEnd VTop a q A B : ℝ}
    (hsol : IsDoubleNullSolution 2 Λ D Omega r phi)
    (hA : 1 ≤ A) (hB : 0 ≤ B) (hU : 0 < U) (hU1 : U ≤ 1)
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (hq : 0 ≤ q)
    (hwidth : |VEnd| ≤ 1) (htop : VTop ≤ 0)
    (hwidthPower : |VEnd|^(q+1) ≤ B*U^(a+2))
    (hcone : ∀ V ∈ Icc VEnd VTop, (u,V) ∈ D)
    (hinterior : ∀ V ∈ Icc VEnd VTop, (u,V) ∈ closure (interior D))
    (hrv : ∀ V ∈ Icc VEnd VTop, 0 < partialV D r (u,V))
    (happrox : ∀ V ∈ Icc VEnd VTop,
      (U^(a+2)+|V|^q)/A ≤ rvA V ∧ rvA V ≤ A*(U^(a+2)+|V|^q) ∧
      U^a/(A*(U^(a+2)+|V|^q)) ≤ gammaA V ∧
      gammaA V ≤ A*U^a/(U^(a+2)+|V|^q))
    (herrors : ∀ V ∈ Icc VEnd VTop,
      |Real.log ((Omega (u,V)/partialV D r (u,V))/gammaA V)| ≤ 1/2 ∧
      |Real.log (partialV D r (u,V)/rvA V)| ≤ 1/2)
    (hdatum : |r (u,VEnd)-U/2| ≤ A*U^(a+2) ∧
      |partialU D r (u,VEnd)+1/2| ≤ A*U^2) :
    let CR := 2*A*(2+B)
    ∀ V ∈ Icc VEnd VTop,
      (U^(a+2)+|V|^q)/(2*A) ≤ partialV D r (u,V) ∧
      partialV D r (u,V) ≤ 2*A*(U^(a+2)+|V|^q) ∧
      gammaA V/2 ≤ Omega (u,V)/partialV D r (u,V) ∧
      Omega (u,V)/partialV D r (u,V) ≤ 2*gammaA V ∧
      U^a/(4*A^2) ≤ Omega (u,V) ∧ Omega (u,V) ≤ 4*A^2*U^a ∧
      |r (u,V)-U/2| ≤ CR*U^(a+2) ∧
      |partialU D r (u,V)+1/2| ≤
        (A+|Λ|/2*(4*A^2)*(1/2+CR))*U^(a+1) := by
  have hA0 : 0 < A := by linarith only [hA]
  have hA2 : 0 ≤ 2*A := by positivity
  have coeff : ∀ V ∈ Icc VEnd VTop,
      (U^(a+2)+|V|^q)/(2*A) ≤ partialV D r (u,V) ∧
      partialV D r (u,V) ≤ 2*A*(U^(a+2)+|V|^q) ∧
      gammaA V/2 ≤ Omega (u,V)/partialV D r (u,V) ∧
      Omega (u,V)/partialV D r (u,V) ≤ 2*gammaA V ∧
      U^a/(4*A^2) ≤ Omega (u,V) ∧ Omega (u,V) ≤ 4*A^2*U^a := by
    intro V hV
    obtain ⟨hr0,hr1,hg0,hg1⟩ := happrox V hV
    have hweight : 0 < U^(a+2)+|V|^q := by positivity
    have hrvA : 0 < rvA V := (div_pos hweight hA0).trans_le hr0
    have hgA : 0 < gammaA V := (by positivity : 0 < U^a/(A*(U^(a+2)+|V|^q))).trans_le hg0
    have hO : 0 < Omega (u,V) := hsol.2.2.2.2.2.1 _ (hcone V hV)
    obtain ⟨g0,g1,r0,r1,O0,O1⟩ := strip2Z0_lapseComparison
      (div_pos hO (hrv V hV)) hgA (hrv V hV) hrvA (herrors V hV).1 (herrors V hV).2
    have hproduct : (Omega (u,V)/partialV D r (u,V))*partialV D r (u,V) = Omega (u,V) :=
      div_mul_cancel₀ _ (hrv V hV).ne'
    rw [hproduct] at O0 O1
    refine ⟨?_,?_,g0,g1,?_,?_⟩
    · calc
        _ = ((U^(a+2)+|V|^q)/A)/2 := by ring
        _ ≤ rvA V/2 := by gcongr
        _ ≤ _ := r0
    · exact r1.trans (by nlinarith only [hr1])
    · calc
        _ = (U^a/(A*(U^(a+2)+|V|^q)))*((U^(a+2)+|V|^q)/A)/4 := by field_simp
        _ ≤ gammaA V*rvA V/4 := by gcongr
        _ ≤ _ := O0
    · calc
        _ ≤ 4*gammaA V*rvA V := O1
        _ ≤ 4*(A*U^a/(U^(a+2)+|V|^q))*(A*(U^(a+2)+|V|^q)) := by gcongr
        _ = _ := by field_simp
  have rbound : ∀ V ∈ Icc VEnd VTop,
      |r (u,V)-U/2| ≤ (2*A*(2+B))*U^(a+2) := by
    intro V hV
    exact strip2Z0_pastRadiusFromIncoming hU hA2 hq ⟨hV.1,hV.2.trans htop⟩ hwidth hwidthPower
      (fun x hx => hcone x ⟨hx.1,hx.2.trans hV.2⟩)
      (hsol.2.2.2.1.differentiableOn (by norm_num))
      (fun x hx => by
        have hxT : x ∈ Icc VEnd VTop := ⟨hx.1,hx.2.trans hV.2⟩
        rw [abs_of_pos (hrv x hxT)]; exact (coeff x hxT).2.1)
      (hdatum.1.trans (by nlinarith only [mul_nonneg hA0.le (Real.rpow_nonneg hU.le (a+2))]))
  have radius : ∀ V ∈ Icc VEnd VTop, |r (u,V)| ≤ (1/2+2*A*(2+B))*U := by
    intro V hV
    have hpower : U^(a+2) ≤ U := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hU hU1
        (by linarith : (1 : ℝ) ≤ a+2)
    calc
      |r (u,V)| = |(r (u,V)-U/2)+U/2| := by congr 1; ring
      _ ≤ |r (u,V)-U/2|+|U/2| := abs_add_le _ _
      _ ≤ (2*A*(2+B))*U^(a+2)+U/2 := by rw [abs_of_pos (by positivity : 0 < U/2)]; gcongr; exact rbound V hV
      _ ≤ (2*A*(2+B))*U+U/2 := by gcongr
      _ = _ := by ring
  have datumU : |partialU D r (u,VEnd)+1/2| ≤ A*U^(a+1) := by
    apply hdatum.2.trans
    apply mul_le_mul_of_nonneg_left _ hA0.le
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hU hU1 (by linarith)
  dsimp only
  intro V hV
  obtain ⟨v0,v1,g0,g1,o0,o1⟩ := coeff V hV
  refine ⟨v0,v1,g0,g1,o0,o1,rbound V hV,?_⟩
  exact strip2Z0_pastIncomingDerivative hsol hU (by positivity) (by positivity)
    ⟨hV.1,hV.2.trans htop⟩ hwidth
    (fun x hx => hcone x ⟨hx.1,hx.2.trans hV.2⟩)
    (fun x hx => hinterior x ⟨hx.1,hx.2.trans hV.2⟩)
    (fun x hx => radius x ⟨hx.1,hx.2.trans hV.2⟩)
    (fun x hx => by
      have hxT : x ∈ Icc VEnd VTop := ⟨hx.1,hx.2.trans hV.2⟩
      rw [abs_of_pos (hsol.2.2.2.2.2.1 _ (hcone x hxT))]
      exact (coeff x hxT).2.2.2.2.2)
    datumU

end CriticalCollapse.RrChainC
