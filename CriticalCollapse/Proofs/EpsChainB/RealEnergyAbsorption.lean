module

public import CriticalCollapse.Proofs.RiiEps.RealBulk
public import CriticalCollapse.Proofs.RiiEps.RealParameter
public import CriticalCollapse.Proofs.Riia291.Smallness

@[expose] public section

namespace CriticalCollapse.EpsChainB

/-- Graph node P:region-ii-epsilon-part-1-proposition#existence-and-c3-uV-eps,
RR64B-CLOSE §§3.2–3.4 (arXiv v1 L.1685–1738): simultaneous numerical
absorption of both boundary terms and all thirteen bulk terms at the
real perturbed index. The cutoff precedes m, the evaluation radius and
both energies. The analytic derivations of the bulk rows are separate
obligations; no graph predecessor is represented by a selected row. -/
theorem realFirstStrip_energyAbsorption (n B : ℝ) (hn : 4 ≤ n) (hB : 0 ≤ B) :
    ∃ U > 0, ∀ m : ℝ, n-0.02 ≤ m → m ≤ n →
      let a := RiiEps.squareParameter m
      let α := RiiEps.alphaParameter m
      let d1 := RiiEps.energyOne m
      let d2 := RiiEps.energyTwo m
      ∀ x E1 E2 : ℝ, 0 < x → x ≤ U →
      E1 ≤ B*(x^(2+(4*m-1)/(4*m^2)) +
        x^((d1+d2+a+5-α)/2) + x^((d1+d2+a+1+α)/2) +
        x^(d1/2+1+(4*m-1)/(8*m^2)) + x^(d1+a+1) +
        x^((d1+3*a+α+1)/2) + x^((d1+d2+a+5-α)/2) +
        x^((d1+4+2*a-α)/2)) →
      E2 ≤ B*(x^((5*m-1)/(2*m^2)) +
        x^((d1+d2+a+1-α)/2) + x^(d2/2+a+2-α) + x^(d2/2+2*a+1) +
        x^((d1+d2+3*a+3-α)/2) + x^(d2+a+3-α) +
        x^((d2+3*a+5-2*α)/2)) →
      E1 ≤ (1/2)*x^d1 ∧ E2 ≤ (1/2)*x^d2 := by
  let μ := RiiEps.bulkMargin n
  have hμ : 0 < μ := (RiiEps.real_bulk_ranges (show 199/50 ≤ n by linarith)).2.2.2.2.2.2.2.2.1
  let H := 8*(B+1)
  have hH : 0 < H := by dsimp [H]; positivity
  obtain ⟨U,hU,HU⟩ := Riia291.power_absorb (a := 0) (b := μ) hμ hH
    (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨min U 1,lt_min hU one_pos,?_⟩
  intro m hml hmn a α d1 d2 x E1 E2 hx hxU hE1 hE2
  have hx1 : x ≤ 1 := hxU.trans (min_le_right _ _)
  have hs : H*x^μ ≤ 1/2 := by
    simpa only [Real.rpow_zero,mul_one] using HU x hx (hxU.trans (min_le_left _ _))
  obtain ⟨_,p0,p1,p2,p3,p4,p5,p6,q0,q1,q2,q3,q4,q5,q6⟩ :=
    RiiEps.real_bulk_exponent_table (RiiEps.real_parameter_lower hn hml) hmn
  have hpow {d p : ℝ} (hp : d+μ ≤ p) : x^p ≤ x^d*x^μ := by
    rw [← Real.rpow_add hx]
    exact Real.rpow_le_rpow_of_exponent_ge hx hx1 hp
  have h1 : E1 ≤ (8*B)*(x^d1*x^μ) := by
    have hs1 := hpow p0
    have hs2 := hpow p1
    have hs3 := hpow p2
    have hs4 := hpow p3
    have hs5 := hpow p4
    have hs6 := hpow p5
    have hs7 := hpow p6
    have hsum : x^(2+(4*m-1)/(4*m^2)) +
        x^((d1+d2+a+5-α)/2) + x^((d1+d2+a+1+α)/2) +
        x^(d1/2+1+(4*m-1)/(8*m^2)) + x^(d1+a+1) +
        x^((d1+3*a+α+1)/2) + x^((d1+d2+a+5-α)/2) +
        x^((d1+4+2*a-α)/2) ≤ 8*(x^d1*x^μ) := by
      linarith only [hs1,hs2,hs3,hs4,hs5,hs6,hs7]
    calc
      E1 ≤ _ := hE1
      _ ≤ B*(8*(x^d1*x^μ)) := mul_le_mul_of_nonneg_left hsum hB
      _ = _ := by ring
  have h2 : E2 ≤ (7*B)*(x^d2*x^μ) := by
    have hs1 := hpow q0
    have hs2 := hpow q1
    have hs3 := hpow q2
    have hs4 := hpow q3
    have hs5 := hpow q4
    have hs6 := hpow q5
    have hs7 := hpow q6
    have hsum : x^((5*m-1)/(2*m^2)) +
        x^((d1+d2+a+1-α)/2) + x^(d2/2+a+2-α) + x^(d2/2+2*a+1) +
        x^((d1+d2+3*a+3-α)/2) + x^(d2+a+3-α) +
        x^((d2+3*a+5-2*α)/2) ≤ 7*(x^d2*x^μ) := by
      linarith only [hs1,hs2,hs3,hs4,hs5,hs6,hs7]
    calc
      E2 ≤ _ := hE2
      _ ≤ B*(7*(x^d2*x^μ)) := mul_le_mul_of_nonneg_left hsum hB
      _ = _ := by ring
  have h8 : 8*B ≤ H := by dsimp [H]; linarith
  have h7 : 7*B ≤ H := by dsimp [H]; linarith
  constructor
  · calc
      E1 ≤ (8*B)*(x^d1*x^μ) := h1
      _ ≤ H*(x^d1*x^μ) := mul_le_mul_of_nonneg_right h8 (by positivity)
      _ = (H*x^μ)*x^d1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)
  · calc
      E2 ≤ (7*B)*(x^d2*x^μ) := h2
      _ ≤ H*(x^d2*x^μ) := mul_le_mul_of_nonneg_right h7 (by positivity)
      _ = (H*x^μ)*x^d2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs (by positivity)

end CriticalCollapse.EpsChainB
