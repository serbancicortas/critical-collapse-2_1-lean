module

public import CriticalCollapse.Proofs.RiiEps.RetainedRefinedForcing

@[expose] public section

namespace CriticalCollapse.RiiEps

/-- In review C-AQ, the linear and cubic scalar forcing terms produce the
three retained moment weights, with the outgoing loss confined to J₂ and J₃. -/
theorem retained_source_forcing_weights
    {n U W h loss outLoss C eps L r re ru rue p pe N Ne gamma gammaE : ℝ}
    (hU : 0 < U) (hU₁ : U ≤ 1) (hW : 0 < W) (hW₁ : W ≤ 1)
    (hloss : 0 ≤ loss) (hout : 0 ≤ outLoss) (hC : 1 ≤ C)
    (he₀ : 0 ≤ eps) (he₁ : eps ≤ 1) :
    let Y := W^(2*n-1)
    let a := U^(-(1 : ℝ))
    let b := W^(-n)*U^(-(1/2 : ℝ))*min 1 (Y/U^h)
    let l := U^(-loss)
    let m := l*W^(-outLoss)
    let g := min 1 (U^h/Y)
    |ru| ≤ C → |rue| ≤ C →
    |p| ≤ C*(a+b) → |pe| ≤ C*(a+b) → |N| ≤ C*a →
    |rue-ru| ≤ C*eps*l →
    |pe-(1-eps)*p| ≤ C*eps*(l*a+(l+m)*b) →
    |Ne-(1-eps)*N| ≤ C*eps*l*a →
    |(re^2)⁻¹| ≤ C*a^2 →
    |(re^2)⁻¹-(r^2)⁻¹| ≤ C*eps*l*a^2 →
    |gammaE| ≤ C*a^2 → |gammaE-gamma| ≤ C*eps*l*a^2 →
    |gamma*r^2| ≤ C*g → |gammaE*re^2| ≤ C*g →
    |gammaE*re^2-gamma*r^2| ≤ C*eps*l*g →
    let force := fun (r ru gamma p N : ℝ) =>
      -(3*L/4)*gamma*p-(L/2)*gamma*r^2*p^3+3*(ru*p+N)/(4*r^2)
    |force re rue gammaE pe Ne-(1-eps)*force r ru gamma p N| ≤
      48*(1+|L|)*C^4*eps*(U^(-3-loss)+W^(-outLoss)*(W^(-n)*
        (U^(-5/2-loss)*min 1 (Y/U^h)))+
        W^(-outLoss)*(W^(-3*n)*U^(-3/2-loss)*g*(min 1 (Y/U^h))^3)) := by
  intro Y a b l m g hru hrue hp hpe hN hdu hdp hdN hi hdi hg hdg hgr hgre hgre' force
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  have hcap : 0 ≤ min 1 (Y/U^h) := le_min zero_le_one (by dsimp only [Y]; positivity)
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hl : 1 ≤ l := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hU hU₁ (neg_nonpos.mpr hloss)
  have hl₀ : 0 ≤ l := zero_le_one.trans hl
  have hm : 0 ≤ m := by dsimp only [m]; positivity
  have hgg : 0 ≤ g := le_min zero_le_one (by dsimp only [Y]; positivity)
  have hg₁ : g ≤ 1 := min_le_left _ _
  have hm₁ : l ≤ m := by
    have hh := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hW hW₁ (neg_nonpos.mpr hout)
    simpa only [one_mul,mul_one,m] using mul_le_mul_of_nonneg_left hh hl₀
  have hsplit := retained_source_split (L := L) (Q := 0) (dU := _) (dL := _)
    ha hb hl hm hgg hg₁ hC he₀ he₁ hru hrue hp hpe hN hdu hdp hdN hi hdi hg hdg hgr hgre hgre'
    (le_refl |rue/(2*re)-ru/(2*r)|) (le_refl |gammaE*re-gamma*r|)
  dsimp only at hsplit
  simp only [mul_zero,sub_zero,abs_zero,add_zero] at hsplit
  have hforce (z v G P A : ℝ) : force z v G P A =
      3/4*((z^2)⁻¹*(v*P+A))-(3*L/4)*(G*P)-(L/2)*(G*z^2*P^3) := by
    dsimp only [force]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hforce re,hforce r]
  refine hsplit.trans ?_
  let t := min 1 (Y/U^h)
  have hpure : l*a^3 = U^(-3-loss) := by
    dsimp only [l,a]
    rw [← Real.rpow_mul_natCast hU.le,← Real.rpow_add hU]
    congr 1
    push_cast
    ring
  have hmixed : m*a^2*b =
      W^(-outLoss)*(W^(-n)*(U^(-5/2-loss)*t)) := by
    dsimp only [m,l,a,b,t]
    rw [← Real.rpow_mul_natCast hU.le]
    have hs : U^(-loss)*U^(-(1 : ℝ)*(2 : ℕ))*U^(-(1/2 : ℝ)) = U^(-5/2-loss) := by
      rw [← Real.rpow_add hU,← Real.rpow_add hU]
      congr 1
      push_cast
      ring
    rw [← hs]
    ring
  have hcubic : g*m*b^3 = W^(-outLoss)*(W^(-3*n)*U^(-3/2-loss)*g*t^3) := by
    dsimp only [m,l,b,t]
    rw [mul_pow,mul_pow,← Real.rpow_mul_natCast hW.le,← Real.rpow_mul_natCast hU.le]
    have hw : -n*(3 : ℕ) = -3*n := by push_cast; ring
    have hu : (-loss)+(-(1/2 : ℝ))*(3 : ℕ) = -3/2-loss := by push_cast; ring
    rw [← hu,Real.rpow_add hU,← hw]
    ring
  calc
    _ ≤ 24*(1+|L|)*C^4*eps*(2*(l*a^3)+2*(m*a^2*b)+2*(g*m*b^3)) := by
      have hPure : l*a^3 ≤ 2*(l*a^3) := by
        linarith only [show 0 ≤ l*a^3 by positivity]
      have hMix := mul_le_mul_of_nonneg_right
        (show l+m ≤ 2*m by linarith only [hm₁]) (show 0 ≤ a^2*b by positivity)
      have hCube := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (show l+m ≤ 2*m by linarith only [hm₁]) hgg)
        (show 0 ≤ b^3 by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [hPure,hMix,hCube]
    _ = _ := by rw [hpure,hmixed,hcubic]; ring

end CriticalCollapse.RiiEps
