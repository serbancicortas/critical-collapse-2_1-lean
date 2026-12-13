module

public import CriticalCollapse.Proofs.O2Chain.J2Uniform

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter Topology MeasureTheory O2Chain

set_option autoImplicit false

/-- At an interior background point the background log lapse has the same
outgoing derivative in each solution domain. This gives the printed identity. -/
theorem o2J2_bracket_of_background_interior
    {D De : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ} {Λ c ε : ℝ}
    {p : ℝ × ℝ} (hSol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hSole : IsDoubleNullSolution 2 Λ De Ωe re φe)
    (hp : p ∈ interior D) (hpe : p ∈ De)
    (hr : partialV D r p ≠ 0) (hre : partialV De re p ≠ 0) :
    let γ := Model2.renormLapse D Ω r
    let γe := Model2.renormLapse De Ωe re
    let B := partialV D (fun q => Real.log (γ q)) p - c ^ 2 / |p.2|
    let Be := partialV De (fun q => Real.log (γe q)) p - ((1 - ε) * c) ^ 2 / |p.2|
    let δℓ := fun q => Real.log (γe q) -
      (ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 * Real.log (γ q))
    Be - B = partialV De δℓ p - ε * (2 - ε) * B := by
  intro γ γe B Be δℓ
  have hpD := interior_subset hp
  have hγ := (o2RiL1_logLapse_differentiable hSol hpD hr).differentiableAt
    (mem_interior_iff_mem_nhds.mp hp)
  have hγe := o2RiL1_logLapse_differentiable hSole hpe hre
  have hEq : partialV De (fun q => Real.log (γ q)) p =
      partialV D (fun q => Real.log (γ q)) p := by
    unfold partialV
    rw [hγ.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hSole.2.1 p hpe),
      hγ.hasFDerivAt.hasFDerivWithinAt.fderivWithin (hSol.2.1 p hpD)]
  apply o2J2_bracket
  exact (o2J2_logDifference ε (hSole.2.1 p hpe) hγ.differentiableWithinAt hγe).trans
    (by rw [hEq])

/-- Subtract the printed boundary sources using the logarithmic bracket identity. -/
theorem o2J2_boundary_of_bracket
    {D De : Set (ℝ × ℝ)} {Ω r Ωe re : ℝ × ℝ → ℝ} {c d Λ u z : ℝ}
    (h : (partialV De (fun q => Real.log (Model2.renormLapse De Ωe re q))
      (u, vCurve d Λ u) - d ^ 2 / |vCurve d Λ u|) -
      (partialV D (fun q => Real.log (Model2.renormLapse D Ω r q))
      (u, vCurve d Λ u) - c ^ 2 / |vCurve d Λ u|) = z) :
    boundaryJ2 De Ωe re d d Λ u - boundaryJ2 D Ω r c d Λ u =
      -(d ^ 2 + 2) * (|vCurve d Λ u| / |u|) * z := by
  rw [← h, boundaryJ2, boundaryJ2]
  ring

/-- The two-domain estimates extend to the closed matching interval by continuity
of the printed source, using the bracket identity at its interior background points. -/
theorem o2J2_twoDomain_estimates
    {D De : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ}
    {Λ c ε a b C loss : ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hSole : IsDoubleNullSolution 2 Λ De Ωe re φe)
    (hΛ : Λ < 0) (hc : 0 < c ^ 2) (hc1 : c ^ 2 ≤ 1)
    (hε : 0 ≤ ε) (hε1 : ε < 1) (hab : a < b) (hb : b < 0) (ha1 : |a| ≤ 1)
    (hC : 0 ≤ C) (hloss : 0 ≤ loss) (hβ : 0 < 2 - alphaC c - loss) :
    let d := (1 - ε) * c
    let p := fun u => (u, vCurve d Λ u)
    let γ := Model2.renormLapse D Ω r
    let γe := Model2.renormLapse De Ωe re
    let B := fun u => partialV D (fun q => Real.log (γ q)) (p u) - c ^ 2 / |(p u).2|
    let Be := fun u => partialV De (fun q => Real.log (γe q)) (p u) - d ^ 2 / |(p u).2|
    let δℓ := fun q => Real.log (γe q) -
      (ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 * Real.log (γ q))
    let ΔJ2 := fun u => boundaryJ2 De Ωe re d d Λ u - boundaryJ2 D Ω r c d Λ u
    (∀ u ∈ Icc a b, p u ∈ D) →
    (∀ u ∈ Ioc a b, p u ∈ interior D) →
    (∀ u ∈ Icc a b, p u ∈ De) →
    (∀ u ∈ Icc a b, partialV D r (p u) ≠ 0) →
    (∀ u ∈ Icc a b, partialV De re (p u) ≠ 0) →
    (∀ u ∈ Icc a b, |B u| ≤ C * |u| ^ (2 - alphaC c) / |(p u).2|) →
    (∀ u ∈ Ioc a b, |partialV De δℓ (p u)| ≤
      C * ε * |u| ^ (2 - alphaC c - loss) / |(p u).2|) →
    (∀ u ∈ Ioc a b, Be u - B u = partialV De δℓ (p u) - ε * (2 - ε) * B u ∧
      ΔJ2 u = -(d ^ 2 + 2) * (|(p u).2| / |u|) *
        (partialV De δℓ (p u) - ε * (2 - ε) * B u)) ∧
    (∀ u ∈ Icc a b, |ΔJ2 u| ≤ 9 * C * ε * |u| ^ (1 - alphaC c - loss)) ∧
    ∀ x y : ℝ, a ≤ x → x ≤ y → y ≤ b →
      (∫ u in x..y, |ΔJ2 u|) ≤ (9 * C / (2 - alphaC c - loss)) * ε *
        |x| ^ (2 - alphaC c - loss) := by
  intro d p γ γe B Be δℓ ΔJ2 hD hInt hDe hr hre hBg hRi
  have hd : 0 < d ^ 2 := by
    dsimp only [d]
    rw [mul_pow]
    exact mul_pos (sq_pos_of_pos (sub_pos.mpr hε1)) hc
  have hd1 : d ^ 2 ≤ 1 := by
    dsimp only [d]
    rw [mul_pow]
    calc
      (1 - ε) ^ 2 * c ^ 2 ≤ 1 * c ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith) hc.le
      _ ≤ 1 := by simpa only [one_mul] using hc1
  have hcont : ContinuousOn ΔJ2 (Icc a b) :=
    (o2J2_boundaryContinuous (cSharp := d) hSole hΛ hd hb hDe hre).sub
      (o2J2_boundaryContinuous (cSharp := c) hSol hΛ hd hb hD hr)
  have hIdentity (u : ℝ) (hu : u ∈ Ioc a b) :
      Be u - B u = partialV De δℓ (p u) - ε * (2 - ε) * B u ∧
      ΔJ2 u = -(d ^ 2 + 2) * (|(p u).2| / |u|) *
        (partialV De δℓ (p u) - ε * (2 - ε) * B u) := by
    have hu' : u ∈ Icc a b := ⟨hu.1.le, hu.2⟩
    have hEq : Be u - B u = partialV De δℓ (p u) - ε * (2 - ε) * B u :=
      o2J2_bracket_of_background_interior (c := c) (ε := ε)
        hSol hSole (hInt u hu) (hDe u hu') (hr u hu') (hre u hu')
    exact ⟨hEq, o2J2_boundary_of_bracket hEq⟩
  let W := fun u : ℝ => 9 * C * ε * |u| ^ (1 - alphaC c - loss)
  have hW : ContinuousOn W (Icc a b) :=
    (continuousOn_id.abs.rpow_const
      (fun u hu => Or.inl (abs_ne_zero.mpr (hu.2.trans_lt hb).ne))).const_mul _
  have hpoint (u : ℝ) (hu : u ∈ Ioc a b) : |ΔJ2 u| ≤ W u := by
    have hu' : u ∈ Icc a b := ⟨hu.1.le, hu.2⟩
    have hu0 := hu.2.trans_lt hb
    have hu1 : |u| ≤ 1 := by
      rw [abs_of_neg hu0]
      rw [abs_of_neg (hab.trans hb)] at ha1
      linarith [hu.1]
    have hv : 0 < |(p u).2| := by
      change 0 < |vCurve d Λ u|
      rw [Riid288.vCurve_eq hd, abs_neg]
      exact abs_pos.mpr (mul_pos (Riid288.curveK_pos d hΛ)
        (Real.rpow_pos_of_pos (abs_pos.mpr hu0.ne) _)).ne'
    rw [(hIdentity u hu).2]
    exact o2J2_pointwise |u| |(p u).2| (alphaC c) loss ε (d ^ 2) C
      (partialV De δℓ (p u)) (B u) (abs_pos.mpr hu0.ne) hu1 hv hloss hε hε1.le
      hd.le hd1 hC (hRi u hu) (hBg u hu')
  have hpointClosed (u : ℝ) (hu : u ∈ Icc a b) : |ΔJ2 u| ≤ W u := by
    have hsub : Ioc a b ⊆ Icc a b := fun _ hx => ⟨hx.1.le, hx.2⟩
    have huClosure : u ∈ closure (Ioc a b) := by rwa [closure_Ioc hab.ne]
    have : (𝓝[Ioc a b] u).NeBot := mem_closure_iff_nhdsWithin_neBot.mp huClosure
    exact le_of_tendsto_of_tendsto ((hcont.abs u hu).mono hsub) ((hW u hu).mono hsub)
      (eventually_nhdsWithin_of_forall hpoint)
  refine ⟨hIdentity, hpointClosed, ?_⟩
  intro x y hx hxy hy
  have hsub : Icc x y ⊆ Icc a b := Icc_subset_Icc hx hy
  have hint := (hcont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hxy
  calc
    _ ≤ (9 * C) * ε / (2 - alphaC c - loss) * |x| ^ (2 - alphaC c - loss) := by
      apply o2J2_integralBound hxy (hy.trans_lt hb) hβ (mul_nonneg (by norm_num) hC) hε hint
      intro u hu
      change |ΔJ2 u| ≤ 9 * C * ε * |u| ^ ((2 - alphaC c - loss) - 1)
      rw [show (2 - alphaC c - loss) - 1 = 1 - alphaC c - loss by ring]
      exact hpointClosed u (hsub hu)
    _ = _ := by ring

/-- The printed derivative formula can be used inside either boundary-source
integral, even when the lower endpoint is the initial cone. Interval
integration only reads the integrand on the left-open interval. -/
theorem o2J2_twoDomain_integralIdentity
    {D De : Set (ℝ × ℝ)} {Ω r φ Ωe re φe : ℝ × ℝ → ℝ}
    {Λ c ε uIn uEnd : ℝ}
    (hSol : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hSole : IsDoubleNullSolution 2 Λ De Ωe re φe)
    (hΛ : Λ < 0) (hd : 0 < ((1 - ε) * c) ^ 2) (huEnd : uEnd < 0) :
    let d := (1 - ε) * c
    let p := fun u => (u, vCurve d Λ u)
    let γ := Model2.renormLapse D Ω r
    let γe := Model2.renormLapse De Ωe re
    let B := fun u => partialV D (fun q => Real.log (γ q)) (p u) - c ^ 2 / |(p u).2|
    let δℓ := fun q => Real.log (γe q) -
      (ε * (2 - ε) * Real.log 2 + (1 - ε) ^ 2 * Real.log (γ q))
    let ΔJ2 := fun u => boundaryJ2 De Ωe re d d Λ u - boundaryJ2 D Ω r c d Λ u
    let rhs := fun u => -(d ^ 2 + 2) * (|(p u).2| / |u|) *
      (partialV De δℓ (p u) - ε * (2 - ε) * B u)
    (∀ u ∈ Icc uIn uEnd, p u ∈ D) →
    (∀ u ∈ Ioc uIn uEnd, p u ∈ interior D) →
    (∀ u ∈ Icc uIn uEnd, p u ∈ De) →
    (∀ u ∈ Icc uIn uEnd, partialV D r (p u) ≠ 0) →
    (∀ u ∈ Icc uIn uEnd, partialV De re (p u) ≠ 0) →
    ∀ a b : ℝ, uIn ≤ a → a ≤ b → b ≤ uEnd →
      IntervalIntegrable rhs volume a b ∧
      (∫ u in a..b, ΔJ2 u) = (∫ u in a..b, rhs u) ∧
      (∫ u in a..b, |ΔJ2 u|) = (∫ u in a..b, |rhs u|) := by
  intro d p γ γe B δℓ ΔJ2 rhs hD hInt hDe hr hre a b ha hab hb
  have hEq : EqOn ΔJ2 rhs (Ioc a b) := by
    intro u hu
    have hLater : u ∈ Ioc uIn uEnd := ⟨ha.trans_lt hu.1, hu.2.trans hb⟩
    have hClosed : u ∈ Icc uIn uEnd := ⟨hLater.1.le, hLater.2⟩
    exact o2J2_boundary_of_bracket (o2J2_bracket_of_background_interior (c := c) (ε := ε)
      hSol hSole (hInt u hLater) (hDe u hClosed) (hr u hClosed) (hre u hClosed))
  have hCont : ContinuousOn ΔJ2 (Icc uIn uEnd) :=
    (o2J2_boundaryContinuous (cSharp := d) hSole hΛ hd huEnd hDe hre).sub
      (o2J2_boundaryContinuous (cSharp := c) hSol hΛ hd huEnd hD hr)
  have hIntegrable := (hCont.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc
    (μ := volume) hab
  refine ⟨hIntegrable.congr (by rwa [uIoc_of_le hab]), ?_, ?_⟩
  · exact intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall
      (by rwa [uIoc_of_le hab]))
  · apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hab]
    exact Filter.Eventually.of_forall fun u hu => congrArg abs (hEq hu)

end CriticalCollapse.Cond
