module

public import CriticalCollapse.Proofs.Prio10.WholeDifferenceCalculus
public import CriticalCollapse.Proofs.BdFam.C2Regularity
public import CriticalCollapse.Proofs.BdFam.SourceNphi

@[expose] public section

namespace CriticalCollapse.Prio10
open Set Elem BdFam Gt36

/-- BD-NPHI and BD-GBAR at two chart labels on the closed slices
(P65-BONDI-DIFFS L.156–200). The mixed scalar slope follows from the
wave equation, using the first outgoing and incoming rows and the
two-sided radius comparison. -/
theorem bd_pair_from_slice_bounds {n : ℕ} (hn : 4 ≤ n)
    {D E : Set (ℝ × ℝ)} {O r phi Oe re pe : ℝ × ℝ → ℝ}
    {Λ u V Ve v w eps eta K B G C4 : ℝ}
    (hu : u < 0) (hu1 : |u| ≤ 1) (huT : |uEps eps| ≤ |u|)
    (hv : v ∈ Icc V 0) (hw : w ∈ Icc Ve 0)
    (he : 0 < eps) (he1 : eps ≤ 1) (heta : 0 ≤ eta)
    (hK : 1 ≤ K) (hB : 1 ≤ B) (hG : 1 ≤ G)
    (hsol : IsDoubleNullSolution 3 Λ D O r phi)
    (hsole : IsDoubleNullSolution 2 Λ E Oe re pe)
    (hD : ∀ x ∈ Icc V v, (u,x) ∈ D)
    (hE : ∀ x ∈ Icc Ve w, (u,x) ∈ E ∧ (u,x) ∈ closure (interior E))
    (hRadius : ∀ x ∈ Icc Ve w, |u|/4 ≤ re (u,x))
    (hIncoming : ∀ x ∈ Icc Ve w, |partialU E re (u,x)| ≤ B ∧
      |partialU E pe (u,x)| ≤ B * |u|^(-1:ℝ))
    (hOutgoing : ∀ x ∈ Icc Ve w,
      |partialV E re (u,x)| ≤ B * (|u|^((1-1/(2*(n:ℝ)))+2) + |x|^(2*n-1:ℕ)) ∧
      |partialV E pe (u,x)| ≤ B * (|u|^((1-1/(2*(n:ℝ)))+1) + |x|^(n-1)*|u|^(-1/2:ℝ)))
    (hBg : ∀ x ∈ Icc V v, |partialV D (partialU D phi) (u,x)| ≤
      B * (|u|^(1-1/(2*(n:ℝ)))+|x|^(n-1)*|u|^(-3/2:ℝ)))
    (hGbg : ∀ x ∈ Icc V v, |partialV D (bondiGammabar D r) (u,x)| ≤
      G * |u|^((1-1/(2*(n:ℝ)))+1))
    (hGe : ∀ x ∈ Icc Ve w, |partialV E (bondiGammabar E re) (u,x)| ≤
      G * |u|^((1-1/(2*(n:ℝ)))+1))
    (hNData : |partialU E pe (u,Ve) - (1-eps)*partialU D phi (u,V)| ≤
      C4 * eps * |u|^(1-(1-1/(2*(n:ℝ)))*((1-1/(2*(n:ℝ)))+1)-eta))
    (hGData : |bondiGammabar E re (u,Ve) - bondiGammabar D r (u,V)| ≤
      C4 * eps * |u|^(2-eta))
    (hW1 : |V| ≤ K * |uEps eps|^(1/(n:ℝ)))
    (hW2 : |V|^n ≤ 2*K^n*|uEps eps|^(((1-1/(2*(n:ℝ)))+2)/2))
    (hW3 : |V|^(2*n) ≤ 4*K^(2*n)*|uEps eps|^((1-1/(2*(n:ℝ)))+2))
    (hW4 : |Ve| ≤ |V|)
    (hNcut : eps ≤ BdSmall2.epsBarSup (1/(n:ℝ))
      ((2*(B^2*4)*(1+1)^(2*n))*(K + 2*K^n + 4*K^(2*n))))
    (hGcut : eps ≤ BdSmall2.epsBarSup (1/(2*(n:ℝ))) ((G * (1+1)) * K)) :
    |partialU E pe (u,w) - (1-eps)*partialU D phi (u,v)| ≤
      (C4+1)*eps*|u|^(1-(1-1/(2*(n:ℝ)))*((1-1/(2*(n:ℝ)))+1)-eta) ∧
    |bondiGammabar E re (u,w) - bondiGammabar D r (u,v)| ≤
      (C4+1)*eps*|u|^(2-eta) := by
  have hWidth : |Ve| ≤ (1:ℝ)*|V| := by simpa only [one_mul] using hW4
  refine ⟨?_, bd_gbar_from_slopes hn hu hu1 huT hv hw he heta hK
    (by norm_num) hG hsol hsole hD (fun x hx => (hE x hx).1)
    hGbg hGe hGData hW1 hWidth hGcut⟩
  exact C2.bdNphi_of_inputs (Omega2 := O) (r := r) hn hu hu1 huT hv hw he he1 heta
    hK (by norm_num) hB (by norm_num) hsole hE hRadius hIncoming
    (fun x hx => (hOutgoing x hx).1) (fun x hx => (hOutgoing x hx).2) hBg
    (Source.chart_slice_REG hw.1 hsole.2.1 (fun x hx => (hE x hx).1)
      (Calc.contDiffOn_partialU hsole.2.1 hsole.2.2.2.2.1))
    (Source.chart_slice_REG hv.1 hsol.2.1 hD
      ((Calc.contDiffOn_partialU hsol.2.1 hsol.2.2.2.2.1).of_le (by norm_num)))
    hNData hW1 hW2 hW3 hWidth hNcut

end CriticalCollapse.Prio10
