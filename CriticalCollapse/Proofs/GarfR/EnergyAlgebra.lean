module

public import Mathlib

@[expose] public section

namespace CriticalCollapse.GarfR

/-- RI-GAPS-A L169-L174: the cubic error I, with a the incoming scalar
error, b the outgoing scalar error, q the incoming radius error and p the
outgoing radius error. These are the derivation's names, not the reversed
last clause in the current RIA-EI graph contract. -/
noncomputable def energyErrorI (r a b q p : ℝ) : ℝ := -(a-b)*(q*b+p*a)/r

/-- RI-GAPS-A L169-L178: the background interaction error II; lU and lV
are the differences of the incoming/outgoing logarithmic radius derivatives,
and gU and gV are the corresponding background scalar derivatives. -/
noncomputable def energyErrorII (a b lU lV gU gV : ℝ) : ℝ :=
  -(a-b)*(lU*gV+lV*gU)

/-- Graph node RIA-EI (RI-GAPS-A L174-L178; arXiv v1 L.1149), intermediate:
the exact four-term bound for I, with no parameter-dependent constant. -/
theorem riaEi_errorI_bound (r a b q p : ℝ) (hr : 0 < r) :
    |energyErrorI r a b q p| ≤
      (1/r)*|p*a*b| + (1/r)*|q*b^2| + (1/r)*|q*a*b| + (1/r)*|p*a^2| := by
  have he : -(a-b)*(q*b+p*a) = p*a*b + q*b^2 + -(q*a*b) + -(p*a^2) := by ring
  unfold energyErrorI
  rw [abs_div, abs_of_pos hr, he]
  have h1 := abs_add_le (p*a*b) (q*b^2)
  have h2 := abs_add_le (p*a*b + q*b^2) (-(q*a*b))
  have h3 := abs_add_le (p*a*b + q*b^2 + -(q*a*b)) (-(p*a^2))
  have hb : |p*a*b + q*b^2 + -(q*a*b) + -(p*a^2)| ≤
      |p*a*b| + |q*b^2| + |-(q*a*b)| + |-(p*a^2)| := by linarith
  simp only [abs_neg] at hb
  calc
    _ ≤ (|p*a*b| + |q*b^2| + |q*a*b| + |p*a^2|)/r :=
      div_le_div_of_nonneg_right hb hr.le
    _ = _ := by ring

/-- Graph node RIA-EI (RI-GAPS-A L177-L178; arXiv v1 L.1150), intermediate:
the exact four-term bound for II in the source's printed term order. -/
theorem riaEi_errorII_bound (a b lU lV gU gV : ℝ) :
    |energyErrorII a b lU lV gU gV| ≤
      |gU*lV*b| + |gV*lU*b| + |gU*lV*a| + |gV*lU*a| := by
  have he : energyErrorII a b lU lV gU gV =
      gU*lV*b + gV*lU*b + -(gU*lV*a) + -(gV*lU*a) := by
    unfold energyErrorII
    ring
  rw [he]
  have h1 := abs_add_le (gU*lV*b) (gV*lU*b)
  have h2 := abs_add_le (gU*lV*b + gV*lU*b) (-(gU*lV*a))
  have h3 := abs_add_le (gU*lV*b + gV*lU*b + -(gU*lV*a)) (-(gV*lU*a))
  have hb : |gU*lV*b + gV*lU*b + -(gU*lV*a) + -(gV*lU*a)| ≤
      |gU*lV*b| + |gV*lU*b| + |-(gU*lV*a)| + |-(gV*lU*a)| := by linarith
  simpa only [abs_neg] using hb

/-- Graph node RIA-EI (RI-GAPS-A L165-L172), intermediate algebra:
subtracting the physical and background scalar wave equations gives the
source difference equation, with a=phiU-gU and b=phiV-gV. -/
theorem riaEi_differenceWave_algebra
    (r rG phiU phiV gU gV mixed mixedG : ℝ)
    (ru rv : ℝ) (hr : r ≠ 0) (hrG : rG ≠ 0)
    (hw : 2*r*mixed = -ru*phiV-rv*phiU)
    (hwG : 2*rG*mixedG = (1/2)*gV-(1/2)*gU) :
    2*(mixed-mixedG) =
      -(ru/r)*(phiV-gV) - (rv/r)*(phiU-gU) -
        ((ru/r+(1/2)/rG)*gV + (rv/r-(1/2)/rG)*gU) := by
  have hm : mixed = (-ru*phiV-rv*phiU)/(2*r) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hr)).2
    nlinarith [hw]
  have hg : mixedG = ((1/2)*gV-(1/2)*gU)/(2*rG) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num) hrG)).2
    nlinarith [hwG]
  rw [hm, hg]
  field_simp
  ring

/-- Graph node RIA-EI (RI-GAPS-A L167-L172), intermediate algebra:
the difference wave equation, multiplied by a-b, is the displayed energy
identity in the derivation's order a=incoming, b=outgoing. -/
theorem riaEi_energy_algebra (r a b q p lU lV gU gV mixed : ℝ)
    (hr : r ≠ 0)
    (hw : 2*mixed = (b-a)/(2*r) - (q*b+p*a)/r - (lU*gV+lV*gU)) :
    2*a*mixed - 2*b*mixed + (a-b)^2/(2*r) =
      energyErrorI r a b q p + energyErrorII a b lU lV gU gV := by
  have he : mixed = ((b-a)/(2*r) - (q*b+p*a)/r - (lU*gV+lV*gU))/2 := by
    linarith
  rw [he]
  unfold energyErrorI energyErrorII
  field_simp
  ring

/-- Graph node RIA-EI (contract diagnostic): a local scalar jet satisfying
the physical scalar wave equation and the zero-background wave equation
need not satisfy the identity with the contract's swapped a,b. This tests
the algebraic transcription only, not a full centre-data solution. -/
theorem riaEi_swappedOrderDiagnostic :
    (2*(1:ℝ)*(1/4) = -(-(1/2))*1-(1/2)*0) ∧
    (2*(0:ℝ)*(1/4)-2*1*(1/4)+(0-1)^2/(2*1) = 0) ∧
    (2*(1:ℝ)*0-2*0*0+(1-0)^2/(2*1) ≠ 0) := by
  norm_num

end CriticalCollapse.GarfR
