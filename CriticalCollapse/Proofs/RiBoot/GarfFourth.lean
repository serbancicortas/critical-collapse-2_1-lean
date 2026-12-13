module

public import CriticalCollapse.Proofs.GarfEight.LapseDerivatives

@[expose] public section

namespace CriticalCollapse.RiBoot

open GarfExact

/-- Graph node R1F-GAR4: the consumed lapse
clause, with actual iterated within-domain derivatives on D0. -/
theorem r1fGar4_lapse (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    |partialV D0 (partialV D0 (partialV D0 (fun q => Real.log (lapse c q)))) p| ≤
      (2*c^2)*|p.2|^(-3:ℝ) :=
  GarfEight.garfEight_lapseThird c hp

/--: closed fourth outgoing scalar derivative. -/
noncomputable def phiVVVV (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  3*c*(5*(a p)^3+20*(a p)^2*b p+29*a p*(b p)^2+16*(b p)^3)/
    (8*(b p)^7*(a p+b p)^4)

/--: closed mixed fourth scalar derivative. -/
noncomputable def phiUVVV (c : ℝ) (p : ℝ × ℝ) : ℝ :=
  3*c*((a p)^2+4*a p*b p+5*(b p)^2)/(8*a p*(b p)^5*(a p+b p)^4)

/-- Graph node R1F-GAR4: differentiating
one landed explicit third derivative gives both fourth-order formulas. -/
theorem r1fGar4_fourthJet (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    Jet (phiVVV c) (phiUVVV c p) (phiVVVV c p) p := by
  obtain ⟨ha,hb,-,-⟩ := garfExact_roots hp
  have hA := garfExact_a_jet hp
  have hB := garfExact_b_jet hp
  have hn : 4*(b p)^5*(a p+b p)^3 ≠ 0 := by positivity
  have h := (((hA.pow 2).scale 3 |>.add ((hA.mul hB).scale 9) |>.add
    ((hB.pow 2).scale 8)).scale c).div
      (((hB.pow 5).scale 4).mul ((hA.add hB).pow 3)) hn
  convert h using 1
  · funext q; dsimp [phiVVV]; ring
  all_goals
    dsimp only [phiUVVV,phiVVVV]
    field_simp [ha.ne',hb.ne',(add_pos ha hb).ne']
    ring

/-- Graph node R1F-GAR4: the formulas
are actual iterated frozen within-domain partial derivatives, including Gamma. -/
theorem r1fGar4_fourthFormulas (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    partialU D0 (partialV D0 (partialV D0 (partialV D0 (phi c)))) p = phiUVVV c p ∧
    partialV D0 (partialV D0 (partialV D0 (partialV D0 (phi c)))) p = phiVVVV c p := by
  have he : Set.EqOn (partialV D0 (partialV D0 (partialV D0 (phi c)))) (phiVVV c) D0 :=
    fun q hq => (garfExact_scalar_jets c hq).2.2.2.2
  rw [DoubleNull.partialU_congr he hp,DoubleNull.partialV_congr he hp]
  exact (r1fGar4_fourthJet c hp).partials hp

/-- Graph node R1F-GAR4: both sharp
fourth-order scalar inequalities, with their absolute source constants. -/
theorem r1fGar4_scalarBounds (c : ℝ) {p : ℝ × ℝ} (hp : p ∈ D0) :
    |partialV D0 (partialV D0 (partialV D0 (partialV D0 (phi c)))) p| ≤
      (15*|c|/8)*|p.1|^(-(1:ℝ)/2)*|p.2|^(-(7:ℝ)/2) ∧
    |partialU D0 (partialV D0 (partialV D0 (partialV D0 (phi c)))) p| ≤
      (3*|c|/8)*|p.1|^(-(3:ℝ)/2)*|p.2|^(-(5:ℝ)/2) := by
  obtain ⟨ha,hb,-,-⟩ := garfExact_roots hp
  have hs := add_pos ha hb
  have hu := le_trans hp.1 hp.2.le
  have hwU := GarfEight.garfEight_halfPower p.1 hu 1
  have hwU3 := GarfEight.garfEight_halfPower p.1 hu 3
  have hwV := GarfEight.garfEight_halfPower p.2 hp.2.le 7
  have hwV5 := GarfEight.garfEight_halfPower p.2 hp.2.le 5
  simp only [Nat.cast_one,Nat.cast_ofNat,pow_one] at hwU hwU3 hwV hwV5
  have hpoly : 0 ≤ (b p)^2*((a p)^2+4*a p*b p+5*(b p)^2) := by positivity
  have hpoly' : 0 ≤ (b p)^2*((a p)^2+4*a p*b p+(b p)^2) := by positivity
  have hcap : a p*(5*(a p)^3+20*(a p)^2*b p+29*a p*(b p)^2+16*(b p)^3) /
      (a p+b p)^4 ≤ 5 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [hpoly]
  have hcap' : (a p)^2*((a p)^2+4*a p*b p+5*(b p)^2)/(a p+b p)^4 ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).2
    nlinarith [hpoly']
  have h1 : |phiVVVV c p| * (a p*(b p)^7) ≤ 15*|c|/8 := by
    calc
      _ = (3*|c|/8) * (a p*(5*(a p)^3+20*(a p)^2*b p+
          29*a p*(b p)^2+16*(b p)^3)/(a p+b p)^4) := by
        simp only [phiVVVV,abs_div,abs_mul,abs_pow,abs_of_pos hb,
          abs_of_pos hs,abs_of_nonneg (show 0 ≤ 5*(a p)^3+20*(a p)^2*b p+
            29*a p*(b p)^2+16*(b p)^3 by positivity),abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
          abs_of_nonneg (by norm_num : (0:ℝ) ≤ 8)]
        field_simp [ha.ne',hb.ne',hs.ne']
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_left hcap (show 0 ≤ 3*|c|/8 by positivity)
        nlinarith [hm]
  have h2 : |phiUVVV c p| * ((a p)^3*(b p)^5) ≤ 3*|c|/8 := by
    calc
      _ = (3*|c|/8) * ((a p)^2*((a p)^2+4*a p*b p+5*(b p)^2)/
          (a p+b p)^4) := by
        simp only [phiUVVV,abs_div,abs_mul,abs_pow,abs_of_pos ha,abs_of_pos hb,
          abs_of_pos hs,abs_of_nonneg (show 0 ≤ (a p)^2+4*a p*b p+5*(b p)^2 by positivity),
          abs_of_nonneg (by norm_num : (0:ℝ) ≤ 3),
          abs_of_nonneg (by norm_num : (0:ℝ) ≤ 8)]
        field_simp [ha.ne',hb.ne',hs.ne']
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_left hcap' (show 0 ≤ 3*|c|/8 by positivity)
        nlinarith [hm]
  rw [(r1fGar4_fourthFormulas c hp).1,(r1fGar4_fourthFormulas c hp).2,
    hwU,hwU3,hwV,hwV5]
  constructor
  · simpa only [a,b,div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm] using
      (le_div_iff₀ (show 0 < a p*(b p)^7 by positivity)).2 h1
  · simpa only [a,b,div_eq_mul_inv,mul_inv_rev,mul_assoc,mul_comm,mul_left_comm] using
      (le_div_iff₀ (show 0 < (a p)^3*(b p)^5 by positivity)).2 h2

end CriticalCollapse.RiBoot
