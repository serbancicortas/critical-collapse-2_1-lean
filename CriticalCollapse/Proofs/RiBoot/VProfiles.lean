module

public import CriticalCollapse.Proofs.RiBoot.Saturation

@[expose] public section

namespace CriticalCollapse.RiBoot

open GarfExact Set Filter Topology

/--: normalized zeroth derivative of g_G. -/
noncomputable def gProfile0 (c y : ℝ) : ℝ := profileRadius y*c/(1+y)

/--: normalized first derivative of g_G. -/
noncomputable def gProfile1 (c y : ℝ) : ℝ :=
  profileRadius y*c*(1+2*y)/(2*(1+y)^2)+c*y^2/(4*profileRadius y*(1+y))

/--: normalized second derivative of g_G. -/
noncomputable def gProfile2 (c y : ℝ) : ℝ :=
  profileRadius y*c*(3+9*y+8*y^2)/(4*(1+y)^3)+
    c*(1+2*y)*y^2/(4*profileRadius y*(1+y)^2)-c*y^4/(16*(profileRadius y)^3*(1+y))

/--: normalized third V derivative,
from the exact third-order product/chain rule. -/
noncomputable def vProfile (c n y : ℝ) : ℝ :=
  -(2*n)*(2*n-1)*(2*n-2)*(2*n-3)*gProfile0 c y +
    (4*(2*n)^2*(2*n-1)*(2*n-2)+3*(2*n)^2*(2*n-1)^2)*gProfile1 c y -
    6*(2*n)^3*(2*n-1)*gProfile2 c y+(2*n)^4*yProfile c y

/-- Graph node R1F-GAR4: the three
lower-order normalized g_G derivatives, derived from the explicit triple. -/
theorem r1fGar4_lowerProfiles (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) (ht : p.1 < p.2) :
    (sqrtRadius p*phiV c p)*b p = gProfile0 c (b p/a p) ∧
    garfG1 c p*(b p)^3 = gProfile1 c (b p/a p) ∧
    garfG2 c p*(b p)^5 = gProfile2 c (b p/a p) := by
  obtain ⟨ha,hb,hA,hB⟩ := garfExact_roots hp
  let y := b p/a p
  let R := profileRadius y
  have hy : 0 < y := div_pos hb ha
  have hy1 : y < 1 := by apply (div_lt_one ha).2; nlinarith
  have hR : 0 < R := Real.sqrt_pos.2 (by nlinarith [sq_nonneg y])
  have hS : sqrtRadius p = a p*R := r1fGar4_radiusProfile hp
  have hby : b p = a p*y := by dsimp [y]; field_simp
  have hasum : a p+a p*y ≠ 0 := by positivity
  change _ = gProfile0 c y ∧ _ = gProfile1 c y ∧ _ = gProfile2 c y
  simp only [garfG1,garfG2,gProfile0,gProfile1,gProfile2,phiV,phiVV,phiVVV]
  rw [hS,hby]
  change _ = R*c/(1+y) ∧
    _ = R*c*(1+2*y)/(2*(1+y)^2)+c*y^2/(4*R*(1+y)) ∧
    _ = R*c*(3+9*y+8*y^2)/(4*(1+y)^3)+c*(1+2*y)*y^2/(4*R*(1+y)^2)-
      c*y^4/(16*R^3*(1+y))
  constructor
  · field_simp [ha.ne',hR.ne',hasum]
  constructor
  · field_simp [ha.ne',hR.ne',hasum]
  · field_simp [ha.ne',hR.ne',hasum]
    ring

/-- Graph node R1F-GAR4: the lower
normalized derivatives have exact limiting coefficients. -/
theorem r1fGar4_lowerProfileZero (c : ℝ) :
    gProfile0 c 0 = Real.sqrt 2*c/2 ∧
    gProfile1 c 0 = Real.sqrt 2*c/4 ∧
    gProfile2 c 0 = 3*Real.sqrt 2*c/8 := by
  have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)).ne'
  have hs2 : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  simp only [gProfile0,gProfile1,gProfile2,profileRadius]
  norm_num only
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1),Real.sqrt_one]
  constructor
  · field_simp [hs]
    rw [hs2]
    ring
  constructor <;> field_simp [hs] <;> (try rw [hs2]) <;> ring

/-- Graph node R1F-GAR4: exact limiting
coefficient after the fourth-power coordinate change. -/
theorem r1fGar4_vProfileZero (c n : ℝ) :
    vProfile c n 0 = -Real.sqrt 2*c*n*(n-1)*(n-2)*(n-3) := by
  obtain ⟨h0,h1,h2⟩ := r1fGar4_lowerProfileZero c
  simp only [vProfile,h0,h1,h2,r1fGar4_profileZero]
  ring

/-- Graph node R1F-GAR4: continuity of
the normalized V expression at the limiting ratio. -/
theorem r1fGar4_vProfileContinuous (c n : ℝ) : ContinuousAt (vProfile c n) 0 := by
  have hR : ContinuousAt profileRadius 0 := by unfold profileRadius; fun_prop
  have hRn : profileRadius 0 ≠ 0 := by norm_num [profileRadius]
  have h0 : ContinuousAt (gProfile0 c) 0 := by unfold gProfile0; fun_prop (disch := norm_num [hRn])
  have h1 : ContinuousAt (gProfile1 c) 0 := by unfold gProfile1; fun_prop (disch := norm_num [hRn])
  have h2 : ContinuousAt (gProfile2 c) 0 := by unfold gProfile2; fun_prop (disch := norm_num [hRn])
  unfold vProfile
  exact (((continuousAt_const.mul h0).add (continuousAt_const.mul h1)).sub
    (continuousAt_const.mul h2)).add (continuousAt_const.mul (r1fGar4_profileContinuous c))

/-- Graph node R1F-GAR4: the n=4
coefficient for the paper parameter c=sqrt(7/8) equals -12 sqrt(7). -/
theorem r1fGar4_vFour :
    -Real.sqrt 2*Real.sqrt (7/8:ℝ)*(4:ℝ)*(4-1)*(4-2)*(4-3) = -12*Real.sqrt 7 := by
  rw [neg_mul,← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  norm_num only
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 7)]
  norm_num
  ring

end CriticalCollapse.RiBoot
