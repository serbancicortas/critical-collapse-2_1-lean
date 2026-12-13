module

public import CriticalCollapse.Proofs.RiEps.GammaBackground
public import CriticalCollapse.Proofs.Ident.DvLogGamma
public import CriticalCollapse.Proofs.Cont180.DnAlgebra2

@[expose] public section
namespace CriticalCollapse.RiEps
open Set DoubleNull

/-- Graph node RIE-G01 (RIEPS-CLOSE §4.2 G2): the logarithmic v jet
of the actual gamma follows from the scalar jet and Ray v. This uses the
frozen within-domain derivative and requires no lapse derivative bound. -/
theorem gammaLogV_bound_of_solution
    {D : Set (ℝ × ℝ)} {O r phi : ℝ × ℝ → ℝ} {Lambda : ℝ}
    (hs : IsDoubleNullSolution 2 Lambda D O r phi)
    {p : ℝ × ℝ} (hp : p ∈ D) {B U V : ℝ}
    (_hB : 0 ≤ B) (hU : 0 < U) (hV : 0 < V)
    (hr : 0 ≤ r p) (hrU : r p ≤ U) (hP : 1/4 ≤ partialV D r p)
    (ha : |partialV D phi p| ≤ B*U^(-(1:ℝ)/2)*V^(-(1:ℝ)/2)) :
    |partialV D (fun q => Real.log (O q/partialV D r q)) p| ≤ 4*B^2/V := by
  have hPn : partialV D r p ≠ 0 := ne_of_gt (by linarith only [hP])
  have hid := Ident.pDvLogGamma_fst hs hp hPn
  change partialV D (fun q => Real.log (O q/partialV D r q)) p = _ at hid
  have hpowU : (U^(-(1:ℝ)/2))^2 = U⁻¹ := by
    rw [← Real.rpow_mul_natCast hU.le]
    norm_num
    exact Real.rpow_neg_one U
  have hpowV : (V^(-(1:ℝ)/2))^2 = V⁻¹ := by
    rw [← Real.rpow_mul_natCast hV.le]
    norm_num
    exact Real.rpow_neg_one V
  have hasq : (partialV D phi p)^2 ≤ B^2*U⁻¹*V⁻¹ := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) ha 2
    simpa only [mul_pow, sq_abs, hpowU, hpowV] using hh
  have hnum : r p*(partialV D phi p)^2 ≤ B^2*V⁻¹ := by
    calc
      _ ≤ U*(B^2*U⁻¹*V⁻¹) := mul_le_mul hrU hasq (sq_nonneg _) hU.le
      _ = _ := by field_simp
  rw [hid, abs_div, abs_of_nonneg (by positivity : 0 ≤ r p*(partialV D phi p)^2),
    abs_of_pos (by linarith only [hP] : 0 < partialV D r p)]
  have hi : (partialV D r p)⁻¹ ≤ 4 := by
    have hh := (inv_le_inv₀ (by linarith only [hP] : 0 < partialV D r p)
      (by norm_num : (0 : ℝ) < 1/4)).2 hP
    norm_num at hh
    exact hh
  calc
    _ = (r p*(partialV D phi p)^2)*(partialV D r p)⁻¹ := div_eq_mul_inv _ _
    _ ≤ (B^2*V⁻¹)*4 := mul_le_mul hnum hi (by positivity) (by positivity)
    _ = _ := by ring

/-- Graph node RIE-G01 (RIEPS-CLOSE §4.2–4.3): the complete i=0,1
conversion for actual C2 solution fields on their common domain. Positivity,
finite differentiability and the background log jet are derived here.
The remaining estimates are exactly the logarithmic comparison, I-d and
D-ell1 numerical clauses used in the source proof. This auxiliary theorem
is not a substitute for instantiating those clauses from full exports. -/
theorem gammaDifference_zero_one_of_solutions (B L : ℝ) (hB : 0 < B) :
    ∃ C > 0, ∀ {c Lambda : ℝ}, c^2 ≤ 1 →
      ∀ {D : Set (ℝ × ℝ)} {O r phi OE rE phiE : ℝ × ℝ → ℝ},
      IsDoubleNullSolution 2 Lambda D O r phi →
      IsDoubleNullSolution 2 Lambda D OE rE phiE →
      ∀ p ∈ D, p ∈ GarfExact.D0 → |p.1| ≤ 1 → 0 ≤ r p → r p ≤ |p.1| →
      1/4 ≤ partialV D r p → 1/4 ≤ partialV D rE p →
      |partialV D phi p| ≤ B*|p.1|^(-(1:ℝ)/2)*|p.2|^(-(1:ℝ)/2) →
      ∀ {a theta eps : ℝ}, 0 ≤ a → 0 < theta → 4*theta ≤ 1 →
      0 ≤ eps → eps ≤ 1 →
      let g := fun q => O q/partialV D r q
      let ge := fun q => OE q/partialV D rE q
      |Real.log (g p)-Real.log (GarfExact.gamma c p)| ≤ B →
      |Real.log (ge p)-(eps*(2-eps)*Real.log 2+(1-eps)^2*Real.log (g p))| ≤
        B*eps*|p.1|^a →
      |partialV D (fun q => Real.log (ge q)-
        (eps*(2-eps)*Real.log 2+(1-eps)^2*Real.log (g q))) p| ≤ B*eps/|p.2| →
      eps*Real.log |p.1/p.2| ≤ L →
      |ge p-g p| ≤ C*theta⁻¹*eps*|p.1/p.2|^(c^2+4*theta) ∧
      |partialV D (fun q => ge q-g q) p| ≤
        C*theta⁻¹*eps*|p.2|⁻¹*|p.1/p.2|^(c^2+4*theta) := by
  let A := B+4*B^2+1
  have hA : 0 < A := by dsimp [A]; positivity
  have hBA : B ≤ A := by dsimp [A]; nlinarith only [sq_nonneg B]
  have hBvA : 4*B^2 ≤ A := by dsimp [A]; linarith only [hB]
  obtain ⟨C,hC,H⟩ := gammaDifference_zero_one_of_garfinkleRemainder A L hA
  refine ⟨C,hC,?_⟩
  intro c Lambda hc D O r phi OE rE phiE hs he p hp hp0 hU1 hr hrU hP hPE ha
    a theta eps ha0 ht ht1 he0 he1 g ge hcomp hrem hremv hcap
  have hPn : partialV D r p ≠ 0 := ne_of_gt (by linarith only [hP])
  have hPEn : partialV D rE p ≠ 0 := ne_of_gt (by linarith only [hPE])
  have dO : DifferentiableWithinAt ℝ O D p := (hs.2.2.1.differentiableOn (by norm_num)) p hp
  have dOE : DifferentiableWithinAt ℝ OE D p := (he.2.2.1.differentiableOn (by norm_num)) p hp
  have dr2 : ContDiffOn ℝ 2 r D := hs.2.2.2.1.of_le (by norm_num)
  have drE2 : ContDiffOn ℝ 2 rE D := he.2.2.2.1.of_le (by norm_num)
  have dg : DifferentiableWithinAt ℝ g D p :=
    Cont180.dwa_div dO (differentiableWithinAt_partialV dr2 hs.2.1 hp) hPn
  have de : DifferentiableWithinAt ℝ ge D p :=
    Cont180.dwa_div dOE (differentiableWithinAt_partialV drE2 he.2.1 hp) hPEn
  have hg : 0 < g p := div_pos (hs.2.2.2.2.2.1 p hp) (by linarith only [hP])
  have hge : 0 < ge p := div_pos (he.2.2.2.2.2.1 p hp) (by linarith only [hPE])
  have hlogv := gammaLogV_bound_of_solution hs hp hB.le
    (abs_pos.mpr (lt_of_le_of_lt hp0.1 hp0.2).ne)
    (abs_pos.mpr hp0.2.ne) hr hrU hP ha
  exact H hc hp0 (hs.2.1 p hp) dg de hg hge hU1 ha0 ht ht1 he0 he1
    (hcomp.trans hBA) (hlogv.trans (by gcongr))
    (hrem.trans (by gcongr)) (hremv.trans (by gcongr)) hcap

end CriticalCollapse.RiEps
