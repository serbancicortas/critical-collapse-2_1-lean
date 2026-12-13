module

public import CriticalCollapse.Proofs.RrChainB.BondiDifferences

@[expose] public section
namespace CriticalCollapse.RrChainB
open Set DoubleNull Alg30

/-- RR-63-DC2-CONS §4.2: keep the background radius on the left
of the wave equation so the mixed scalar estimate includes the centre. -/
theorem rr63Dc2Cons_weightedBackgroundMixed
    {D : Set (ℝ × ℝ)} {L : ℝ} {O r f : ℝ × ℝ → ℝ}
    (hs : IsDoubleNullSolution 3 L D O r f) {p : ℝ × ℝ} (hp : p ∈ D)
    {M : ℝ} (hr : 0 ≤ r p) (hM : 0 ≤ M)
    (hru : |partialU D r p| ≤ 1) (hrv : |partialV D r p| ≤ 1)
    (hfu : |partialU D f p| ≤ M) (hfv : |partialV D f p| ≤ M) :
    r p*|partialU D (partialV D f) p| ≤ M := by
  have hw := (hs.2.2.2.2.2.2 p hp).1
  have he := congrArg abs hw
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 2*r p by positivity)] at he
  have HT := abs_sub (-(partialU D r p*partialV D f p))
    (partialV D r p*partialU D f p)
  rw [abs_neg,abs_mul,abs_mul,← he] at HT
  have h₁ := mul_le_mul hru hfv (abs_nonneg _) (zero_le_one : (0:ℝ) ≤ 1)
  have h₂ := mul_le_mul hrv hfu (abs_nonneg _) (zero_le_one : (0:ℝ) ≤ 1)
  linarith only [HT,h₁,h₂]

/-- RR-63-DC2-CONS §4.2: the improved mixed scalar row and the
background product row have the same radial-null weight. The product
form includes a zero background radius. -/
theorem rr63Dc2Cons_radialNullMajorants
    {r V X h s Q j eps B A D : ℝ} (hr : 0 ≤ r) (hV : 0 < V)
    (hh : 0 < h) (hXh : X*h^2 = 1) (hs : 0 ≤ s) (hQ : 0 ≤ Q)
    (hj : 1 ≤ j) (he : 0 ≤ eps) (hB : 0 ≤ B) (hrV : r/V ≤ X)
    (hA : |A| ≤ B*eps*j*r/V*s*h*Q)
    (hD : |D| ≤ B^2*eps*r/V*s*h*Q) :
    4*|A|+16*|D| ≤ (4*B+16*B^2)*(eps*j*s*Q/h) := by
  have hj0 := zero_le_one.trans hj
  have hh0 := hh.le
  have hXh' : X*h = h⁻¹ := by
    rw [← one_div]
    apply (eq_div_iff hh.ne').2
    nlinarith only [hXh]
  let Y := eps*j*s*Q/h
  have hR : r/V*h ≤ h⁻¹ := (mul_le_mul_of_nonneg_right hrV hh.le).trans_eq hXh'
  have ha : |A| ≤ B*Y := hA.trans (by
    calc
      _ = (B*eps*j*s*Q)*(r/V*h) := by ring
      _ ≤ (B*eps*j*s*Q)*h⁻¹ := by gcongr
      _ = _ := by dsimp [Y]; ring)
  have hd : |D| ≤ B^2*Y := hD.trans (by
    calc
      _ = (B^2*eps*s*Q)*(r/V*h) := by ring
      _ ≤ (B^2*eps*s*Q)*h⁻¹ := by gcongr
      _ ≤ ((B^2*eps*s*Q)*h⁻¹)*j := le_mul_of_one_le_right (by positivity) hj
      _ = _ := by dsimp [Y]; ring)
  change _ ≤ _ * Y
  nlinarith only [ha,hd]

/-- RR-63-DC2-CONS §4.3: the four geometric products in the second
radial gamma-bar conversion are controlled by the subcritical radius
weight, including both mixed radius differences. -/
theorem rr63Dc2Cons_gammabarSecondMajorants
    {r X s Q j eps B W f₁ f₂ fe₁ d₁ d₂ p₁ p₂ b : ℝ}
    (hr : 0 ≤ r) (hX : 0 ≤ X) (hs : 0 ≤ s) (hQ : 0 ≤ Q)
    (hj : 1 ≤ j) (he : 0 ≤ eps) (hB : 0 ≤ B) (hW : 0 ≤ W)
    (hrW : r^2*s ≤ W)
    (hf₁ : |f₁| ≤ B*r*s) (hfe₁ : |fe₁| ≤ B*r*s)
    (hf₂ : |f₂| ≤ B*X*s)
    (hd₁ : |d₁| ≤ B*eps*j*r*s*Q) (hd₂ : |d₂| ≤ B*eps*j*X*s*Q)
    (hp₁ : |p₁| ≤ B*eps*r^2*s*Q)
    (hp₂ : |p₂| ≤ B*eps*j*r*X*s*Q) (hb : |b| ≤ B*r*X*s) :
    16*|d₂|+128*|f₂| *|p₁|+64*|p₂| *|fe₁|+64*|b| *|d₁|+
        768*|b| *|f₁| *|p₁| ≤
      (16*B+256*B^2*W+768*B^3*W^2)*(eps*j*X*s*Q) := by
  let T := eps*j*X*s*Q
  let T₀ := eps*X*s*Q
  have hj0 := zero_le_one.trans hj
  have hT₀ : 0 ≤ T₀ := by dsimp [T₀]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hT01 : T₀ ≤ T := by
    rw [show T = T₀*j by dsimp [T,T₀]; ring]
    exact le_mul_of_one_le_right hT₀ hj
  have h₁ : |d₂| ≤ B*T := hd₂.trans_eq (by dsimp [T]; ring)
  have h₂ : |f₂| *|p₁| ≤ B^2*W*T := by
    calc
      _ ≤ (B*X*s)*(B*eps*r^2*s*Q) := by gcongr
      _ = B^2*(r^2*s)*T₀ := by dsimp [T₀]; ring
      _ ≤ _ := by gcongr
  have h₃ : |p₂| *|fe₁| ≤ B^2*W*T := by
    calc
      _ ≤ (B*eps*j*r*X*s*Q)*(B*r*s) := by gcongr
      _ = B^2*(r^2*s)*T := by dsimp [T]; ring
      _ ≤ _ := by gcongr
  have h₄ : |b| *|d₁| ≤ B^2*W*T := by
    calc
      _ ≤ (B*r*X*s)*(B*eps*j*r*s*Q) := by gcongr
      _ = B^2*(r^2*s)*T := by dsimp [T]; ring
      _ ≤ _ := by gcongr
  have h₅ : |b| *|f₁| *|p₁| ≤ B^3*W^2*T := by
    calc
      _ ≤ (B*r*X*s)*(B*r*s)*(B*eps*r^2*s*Q) := by gcongr
      _ = B^3*(r^2*s)^2*T₀ := by dsimp [T₀]; ring
      _ ≤ _ := by gcongr
  change _ ≤ _ * T
  nlinarith only [h₁,h₂,h₃,h₄,h₅]

/-- RR-63-DC2-CONS §4.3 using the radial radius equation. Once the
equation replaces the mixed third radius derivative, the three
remaining products use only the sharp first gamma differences. -/
theorem rr63Dc2Cons_gammabarFromGamma
    {r rE V X s Q eps B W g ge gv gev p pE : ℝ}
    (hr : 0 ≤ r) (hV : 0 < V) (hX : 1 ≤ X) (hs : 0 ≤ s) (hQ : 0 ≤ Q)
    (he : 0 ≤ eps) (hB : 0 ≤ B) (hW : 0 ≤ W) (hrV : r/V ≤ X) (hrW : r^2*s ≤ W)
    (hp : 1/4 ≤ p) (hpE : 1/4 ≤ pE)
    (hγ : |ge-g| ≤ B*eps*s*Q) (hγv : |gev-gv| ≤ B*eps*s/V*Q)
    (hgv : |gv| ≤ B*s/V) (hgev : |gev| ≤ B*s/V*Q)
    (hdr : |rE-r| ≤ B*eps*r) (hdp : |pE-p| ≤ B*eps*r^2*s*Q) :
    |(ge+rE*gev/pE)-(g+r*gv/p)| ≤ (5*B+4*B^2+16*B^2*W)*(eps*X*s*Q) := by
  let T := eps*X*s*Q
  have hX0 := zero_le_one.trans hX
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hRT : eps*(r/V)*s*Q ≤ T := by
    dsimp only [T]
    gcongr
  have hγ' : |ge-g| ≤ B*T := hγ.trans (by
    calc
      _ ≤ (B*eps*s*Q)*X := le_mul_of_one_le_right (by positivity) hX
      _ = _ := by dsimp [T]; ring)
  have hProd : |rE*gev-r*gv| ≤ (B^2+B)*T := by
    rw [show rE*gev-r*gv = (rE-r)*gev+r*(gev-gv) by ring]
    calc
      _ ≤ |rE-r| *|gev|+r*|gev-gv| := by
        simpa only [abs_mul,abs_of_nonneg hr] using abs_add_le ((rE-r)*gev) (r*(gev-gv))
      _ ≤ (B*eps*r)*(B*s/V*Q)+r*(B*eps*s/V*Q) := by
        gcongr
      _ = (B^2+B)*(eps*(r/V)*s*Q) := by ring
      _ ≤ (B^2+B)*T := mul_le_mul_of_nonneg_left hRT (by positivity)
  have hSmall : |r*gv| *|pE-p| ≤ B^2*W*T := by
    rw [abs_mul,abs_of_nonneg hr]
    calc
      _ ≤ r*(B*s/V)*(B*eps*r^2*s*Q) := by gcongr
      _ = B^2*(r^2*s)*(eps*(r/V)*s*Q) := by ring
      _ ≤ _ := by gcongr
  let jet : RRBDLJet := ⟨r*gv,rE*gev,p,pE,0,0,0,0⟩
  have hbd := rrBdl_bound1 jet hp hpE
  change |rE*gev/pE-r*gv/p| ≤ 4*|rE*gev-r*gv|+16*|r*gv| *|pE-p| at hbd
  rw [show (ge+rE*gev/pE)-(g+r*gv/p) = (ge-g)+(rE*gev/pE-r*gv/p) by ring]
  refine (abs_add_le _ _).trans ?_
  nlinarith only [hbd,hγ',hProd,hSmall]

end CriticalCollapse.RrChainB
