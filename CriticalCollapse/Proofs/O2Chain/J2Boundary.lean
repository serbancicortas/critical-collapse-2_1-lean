module

public import CriticalCollapse.Proofs.O2Chain.Boundary
public import CriticalCollapse.Proofs.O2Chain.Background
public import CriticalCollapse.Proofs.O2Chain.Summability

@[expose] public section

namespace CriticalCollapse.O2Chain

open Set MeasureTheory

/-- Graph node O2-J2 (RR-O2 §2, J2; §3.1, O2-4): the printed J2
summand, using `cSharp=cε` for the perturbed solution and `cSharp=c` for
the background. Both summands use the perturbed matching curve. -/
noncomputable def boundaryJ2 (D : Set (ℝ × ℝ)) (Ω2 r : ℝ × ℝ → ℝ)
    (cSharp cε Λ u : ℝ) : ℝ :=
  -(((cε ^ 2 + 2) * (|vCurve cε Λ u| / |u|)) *
    (partialV D (fun p => Real.log (Model2.renormLapse D Ω2 r p))
      (u, vCurve cε Λ u) - cSharp ^ 2 / |vCurve cε Λ u|))

/-- Graph node O2-J2 (RR-O2 §3.1): the actual source summands satisfy
the printed bracket cancellation, with frozen within-domain derivatives. -/
theorem o2J2_boundaryIdentity
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hSole : IsDoubleNullSolution 2 Λ D Ω2e re φe)
    (c ε u : ℝ) (hp : (u, vCurve ((1 - ε) * c) Λ u) ∈ D)
    (hvr : partialV D r (u, vCurve ((1 - ε) * c) Λ u) ≠ 0)
    (hvre : partialV D re (u, vCurve ((1 - ε) * c) Λ u) ≠ 0) :
    let cε := (1 - ε) * c
    let p : ℝ × ℝ := (u, vCurve cε Λ u)
    let γ := Model2.renormLapse D Ω2 r
    let γe := Model2.renormLapse D Ω2e re
    boundaryJ2 D Ω2e re cε cε Λ u - boundaryJ2 D Ω2 r c cε Λ u =
      -(cε ^ 2 + 2) * (|vCurve cε Λ u| / |u|) *
        (partialV D (fun q => Real.log (γe q) -
          (ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 * Real.log (γ q))) p -
          ε * (2 - ε) * (partialV D (fun q => Real.log (γ q)) p -
            c ^ 2 / |vCurve cε Λ u|)) := by
  dsimp only
  have h := o2J2_bracket_of_solutions hSol hSole hp hvr hvre c ε
  dsimp only at h
  unfold boundaryJ2
  rw [show -( ((1 - ε) * c) ^ 2 + 2) *
      (|vCurve ((1 - ε) * c) Λ u| / |u|) =
      -((((1 - ε) * c) ^ 2 + 2) *
      (|vCurve ((1 - ε) * c) Λ u| / |u|)) by ring]
  rw [← h]
  ring

/-- Graph node O2-J2 (RR-O2 §3.1–3.4): specialize the summable bound
to the genuine source J2 summands. The two estimates are exactly the local
clauses consumed from O2-BG-CE and O2-RI-L1; this lemma does not assert those
unproved predecessor contracts. -/
theorem o2J2_boundaryPointwise
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hSole : IsDoubleNullSolution 2 Λ D Ω2e re φe)
    (c ε u C loss : ℝ) (hΛ : Λ < 0) (hc : 0 < c ^ 2) (hc1 : c ^ 2 ≤ 1)
    (hε : 0 ≤ ε) (hε1 : ε < 1) (hu : u < 0) (hu1 : |u| ≤ 1)
    (hC : 0 ≤ C) (hloss : 0 ≤ loss)
    (hp : (u, vCurve ((1 - ε) * c) Λ u) ∈ D)
    (hvr : partialV D r (u, vCurve ((1 - ε) * c) Λ u) ≠ 0)
    (hvre : partialV D re (u, vCurve ((1 - ε) * c) Λ u) ≠ 0)
    (hBg : |partialV D (fun q => Real.log (Model2.renormLapse D Ω2 r q))
          (u, vCurve ((1 - ε) * c) Λ u) - c ^ 2 / (|vCurve ((1 - ε) * c) Λ u|)| ≤
        C * |u| ^ (2 - c ^ 2 * (c ^ 2 + 1)) / |vCurve ((1 - ε) * c) Λ u|)
    (hRi : |partialV D (fun q => Real.log (Model2.renormLapse D Ω2e re q) -
          (ε * (2 - ε) * Real.log 2 +
            (1 - ε) ^ 2 * Real.log (Model2.renormLapse D Ω2 r q)))
          (u, vCurve ((1 - ε) * c) Λ u)| ≤
        C * ε * |u| ^ (2 - c ^ 2 * (c ^ 2 + 1) - loss) /
          |vCurve ((1 - ε) * c) Λ u|) :
    |boundaryJ2 D Ω2e re ((1 - ε) * c) ((1 - ε) * c) Λ u -
      boundaryJ2 D Ω2 r c ((1 - ε) * c) Λ u| ≤
        9 * C * ε * |u| ^ (1 - c ^ 2 * (c ^ 2 + 1) - loss) := by
  have hce : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith)) hc
  have hv : 0 < |vCurve ((1 - ε) * c) Λ u| := by
    rw [Riid288.vCurve_eq hce, abs_neg, abs_of_pos
      (mul_pos (Riid288.curveK_pos _ hΛ) (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _))]
    exact mul_pos (Riid288.curveK_pos _ hΛ)
      (Real.rpow_pos_of_pos (abs_pos.mpr hu.ne) _)
  have hce1 : ((1 - ε) * c) ^ 2 ≤ 1 := by
    rw [mul_pow]
    have h1 : (1 - ε) ^ 2 ≤ 1 := by nlinarith
    exact (mul_le_mul_of_nonneg_right h1 hc.le).trans (by simpa using hc1)
  rw [o2J2_boundaryIdentity hSol hSole c ε u hp hvr hvre]
  exact o2J2_pointwise |u| |vCurve ((1 - ε) * c) Λ u|
    (c ^ 2 * (c ^ 2 + 1)) loss ε (((1 - ε) * c) ^ 2) C _ _
    (abs_pos.mpr hu.ne) hu1 hv hloss hε hε1.le (sq_nonneg _) hce1 hC hRi hBg

/-- Graph node O2-J2 (RR-O2 §3.4, O2-L2): source J2 summands are
continuous along a compact negative matching-curve interval. This supplies
integrability from the solution class rather than assuming it as a new input. -/
theorem o2J2_boundaryContinuous
    {Λ cSharp cε a b : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hΛ : Λ < 0) (hcε : 0 < cε ^ 2) (hb : b < 0)
    (hcurve : ∀ u ∈ Icc a b, (u, vCurve cε Λ u) ∈ D)
    (hrv : ∀ u ∈ Icc a b, partialV D r (u, vCurve cε Λ u) ≠ 0) :
    ContinuousOn (boundaryJ2 D Ω2 r cSharp cε Λ) (Icc a b) := by
  have hu (u : ℝ) (hu : u ∈ Icc a b) : u < 0 := hu.2.trans_lt hb
  have hv (u : ℝ) (hu' : u ∈ Icc a b) : vCurve cε Λ u ≠ 0 := by
    rw [Riid288.vCurve_eq hcε]
    exact neg_ne_zero.mpr (mul_ne_zero (Riid288.curveK_pos _ hΛ).ne'
      (Real.rpow_pos_of_pos (abs_pos.mpr (hu u hu').ne) _).ne')
  have hvc : ContinuousOn (vCurve cε Λ) (Icc a b) := by
    unfold vCurve
    exact ((continuousOn_id.abs.rpow_const
      (fun u hu' => Or.inl (abs_ne_zero.mpr (hu u hu').ne))).const_mul _).neg
  have hmap : ContinuousOn (fun u => (u, vCurve cε Λ u)) (Icc a b) :=
    continuousOn_id.prodMk hvc
  have hrad := hSol.2.2.2.1.continuousOn.comp hmap hcurve
  have hdrad := (DoubleNull.contDiffOn_partialV (n := 1)
    (hSol.2.2.2.1.of_le (by norm_num)) hSol.2.1).continuousOn.comp hmap hcurve
  have hscalar := (DoubleNull.contDiffOn_partialV (n := 1)
    hSol.2.2.2.2.1 hSol.2.1).continuousOn.comp hmap hcurve
  have hray : ContinuousOn (fun u =>
      r (u, vCurve cε Λ u) * (partialV D φ (u, vCurve cε Λ u)) ^ 2 /
        partialV D r (u, vCurve cε Λ u)) (Icc a b) :=
    (hrad.mul (hscalar.pow 2)).div hdrad hrv
  have hlog : ContinuousOn (fun u =>
      partialV D (fun q => Real.log (Model2.renormLapse D Ω2 r q))
        (u, vCurve cε Λ u)) (Icc a b) := by
    apply hray.congr
    intro u hu'
    exact (Ident.pDvLogGamma_fst hSol (hcurve u hu') (hrv u hu'))
  unfold boundaryJ2
  exact (((hvc.abs.div continuousOn_id.abs
    (fun u hu' => abs_ne_zero.mpr (hu u hu').ne)).const_mul _).mul
      (hlog.sub (continuousOn_const.div hvc.abs
        (fun u hu' => abs_ne_zero.mpr (hv u hu'))))).neg

/-- Graph node O2-J2 (RR-O2 §3.4): integrated O2-L2 for the actual
J2 summands on the negative matching curve. The coefficient is explicit and
independent of the two integration endpoints. -/
theorem o2J2_boundaryIntegral
    {Λ : ℝ} {D : Set (ℝ × ℝ)} {Ω2 r φ Ω2e re φe : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω2 r φ)
    (hSole : IsDoubleNullSolution 2 Λ D Ω2e re φe)
    (c ε a b C loss : ℝ) (hΛ : Λ < 0) (hc : 0 < c ^ 2) (hc1 : c ^ 2 ≤ 1)
    (hε : 0 ≤ ε) (hε1 : ε < 1) (hab : a ≤ b) (hb : b < 0) (ha1 : |a| ≤ 1)
    (hC : 0 ≤ C) (hloss : 0 ≤ loss) (hβ : 0 < 2 - c ^ 2 * (c ^ 2 + 1) - loss)
    (hcurve : ∀ u ∈ Icc a b, (u, vCurve ((1 - ε) * c) Λ u) ∈ D)
    (hvr : ∀ u ∈ Icc a b, partialV D r (u, vCurve ((1 - ε) * c) Λ u) ≠ 0)
    (hvre : ∀ u ∈ Icc a b, partialV D re (u, vCurve ((1 - ε) * c) Λ u) ≠ 0)
    (hBg : ∀ u ∈ Icc a b,
      |partialV D (fun q => Real.log (Model2.renormLapse D Ω2 r q))
          (u, vCurve ((1 - ε) * c) Λ u) - c ^ 2 / (|vCurve ((1 - ε) * c) Λ u|)| ≤
        C * |u| ^ (2 - c ^ 2 * (c ^ 2 + 1)) / |vCurve ((1 - ε) * c) Λ u|)
    (hRi : ∀ u ∈ Icc a b,
      |partialV D (fun q => Real.log (Model2.renormLapse D Ω2e re q) -
          (ε * (2 - ε) * Real.log 2 +
            (1 - ε) ^ 2 * Real.log (Model2.renormLapse D Ω2 r q)))
          (u, vCurve ((1 - ε) * c) Λ u)| ≤
        C * ε * |u| ^ (2 - c ^ 2 * (c ^ 2 + 1) - loss) /
          |vCurve ((1 - ε) * c) Λ u|) :
    (∫ u in a..b, |boundaryJ2 D Ω2e re ((1 - ε) * c) ((1 - ε) * c) Λ u -
      boundaryJ2 D Ω2 r c ((1 - ε) * c) Λ u|) ≤
        (9 * C / (2 - c ^ 2 * (c ^ 2 + 1) - loss)) * ε *
          |a| ^ (2 - c ^ 2 * (c ^ 2 + 1) - loss) := by
  have hce : 0 < ((1 - ε) * c) ^ 2 := by
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (by linarith)) hc
  have hcont := (o2J2_boundaryContinuous (cSharp := (1 - ε) * c) hSole hΛ hce hb hcurve hvre).sub
    (o2J2_boundaryContinuous (cSharp := c) hSol hΛ hce hb hcurve hvr)
  have hint := hcont.intervalIntegrable_of_Icc (μ := volume) hab
  have hbound (u : ℝ) (hu : u ∈ Icc a b) :=
    o2J2_boundaryPointwise hSol hSole c ε u C loss hΛ hc hc1 hε hε1
      (hu.2.trans_lt hb)
      (by rw [abs_of_neg (hu.2.trans_lt hb), abs_of_neg (hab.trans_lt hb)] at *; linarith [hu.1])
      hC hloss (hcurve u hu) (hvr u hu) (hvre u hu) (hBg u hu) (hRi u hu)
  have h := o2J2_integralBound hab hb hβ (by positivity : 0 ≤ 9 * C) hε hint
    (fun u hu => by convert hbound u hu using 1 <;> congr 1 <;> ring)
  convert h using 1 <;> ring

end CriticalCollapse.O2Chain
