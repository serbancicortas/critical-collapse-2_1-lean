module

public import CriticalCollapse.Proofs.BnChainB.RadialInterval
public import CriticalCollapse.Proofs.BnChainE.SolutionExtension
public import CriticalCollapse.Proofs.BnChainE.TopData
public import CriticalCollapse.Proofs.Bnc181.Assembly
public import CriticalCollapse.Proofs.Calc.PartialCalc
public import CriticalCollapse.Proofs.DoubleNull.Diffeo
public import CriticalCollapse.Proofs.GammaCe.GammaFormula
public import CriticalCollapse.Proofs.Tr215.RadiusPositivity
public import CriticalCollapse.Section3.PhiCenterLog

@[expose] public section

namespace CriticalCollapse.Cond

open Set Function DoubleNull Bnc181 BnChainB

set_option autoImplicit false

/-- An increasing chart of the prescribed top data carries positivity of the
background radius derivative to the solution, including the two endpoints. -/
theorem bndThmp_member_positive {Λ a t X l b : ℝ} {Dbg : Set (ℝ × ℝ)}
    {K : ℝ → ℝ} {Ω r φ rbg : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hat : a < t) (htX : t < X)
    (hchart : IsIncrDiffeoOn 4 K (invFunOn K (Icc l b)) (Icc l b) (Icc t X))
    (hbg : DifferentiableOn ℝ rbg Dbg)
    (hbgmap : ∀ V ∈ Icc l b, (t, V) ∈ Dbg)
    (hbgslope : ∀ V ∈ Icc l b, 0 < partialV Dbg rbg (t, V))
    (hsol : IsDoubleNullSolution 3 Λ (bnc04Domain a t X) Ω r φ)
    (htop : ∀ V ∈ Icc l b, r (t, K V) = rbg (t, V))
    (hcentre : ∀ p ∈ bnc04Domain a t X ∩ centerLine,
      r p = 0 ∧ partialV (bnc04Domain a t X) r p = 1 / 2) :
    ∀ p ∈ bnc04Domain a t X, 0 < partialV (bnc04Domain a t X) r p := by
  let D := bnc04Domain a t X
  have hline (v : ℝ) (hv : v ∈ Icc t X) : (t, v) ∈ D :=
    ⟨hat.le, le_rfl, hv.1, hv.2⟩
  have hrdiff := hsol.2.2.2.1.differentiableOn (by norm_num)
  have htrace (v : ℝ) (hv : v ∈ Icc t X) : 0 < partialV D r (t, v) := by
    let V := invFunOn K (Icc l b) v
    have hV : V ∈ Icc l b := hchart.mapsTo_inv hv
    have hKv : K V = v := hchart.rightInvOn hv
    have hK := hchart.hasDerivWithinAt (by norm_num) hV
    have hr := GammaCe.trace_hasDerivWithinAt hline (hrdiff _ (hline _ (hchart.mapsTo hV)))
    have hR := (hr.comp V hK hchart.mapsTo).congr
      (fun W hW => (htop W hW).symm) (htop V hV).symm
    have hB := GammaCe.trace_hasDerivWithinAt hbgmap (hbg _ (hbgmap V hV))
    have he := (hchart.uniqueDiffOn V hV).eq_deriv _ hR hB
    rw [hKv] at he
    exact pos_of_mul_pos_left (he ▸ hbgslope V hV)
      (hchart.derivWithin_pos (by norm_num) hV).le
  have hc : ContinuousOn (fun v => partialV D r (t, v)) (Icc t X) :=
    (Calc.contDiffOn_partialV hsol.2.1 hsol.2.2.2.1).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) hline
  obtain ⟨v, hv, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr htX.le) hc
  exact Tr215.bndPosp_outgoing_pos hsol hΛ.le (htrace v hv)
    (fun p hp he => hcentre p ⟨hp, he⟩) fun w hw => hmin hw

/-- The strict endpoint margin and the positive solution slope yield the closed
inverse and the radial scalar on the entire interval in the continuity claim. -/
theorem bndThmp_member_radial {Λ a t X R : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hat : a < t) (htX : t < X) (hR : 0 < R) (hreach : R < r (a, X))
    (hsol : IsDoubleNullSolution 3 Λ (bnc04Domain a t X) Ω r φ)
    (hcentre : r (a, a) = 0)
    (hslope : ∀ p ∈ bnc04Domain a t X, 0 < partialV (bnc04Domain a t X) r p) :
    let I := Icc a X
    let J := Icc 0 (r (a, X))
    let A := fun v => r (a, v)
    StrictMonoOn A I ∧ BijOn A I J ∧
      ContDiffOn ℝ 4 (invFunOn A I) J ∧ ContDiffOn ℝ 3 (coneDatum a a X r φ) (Icc 0 R) := by
  intro I J A
  have hline (v : ℝ) (hv : v ∈ I) : (a, v) ∈ bnc04Domain a t X :=
    ⟨le_rfl, hat.le, hv.1, hv.2⟩
  have haX := hat.trans htX
  have hr : ContDiffOn ℝ 4 A I :=
    hsol.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hline
  have hφ : ContDiffOn ℝ 3 (fun v => φ (a, v)) I :=
    hsol.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hline
  have hp (v : ℝ) (hv : v ∈ I) : 0 < derivWithin A I v := by
    rw [(GammaCe.trace_hasDerivWithinAt hline
      (hsol.2.2.2.1.differentiableOn (by norm_num) _ (hline v hv))).derivWithin
      (uniqueDiffOn_Icc haX v hv)]
    exact hslope _ (hline v hv)
  let μ := r (a, X) - R
  have hμ : 0 < μ := sub_pos.mpr hreach
  have hmargin : R + μ ≤ r (a, X) := by dsimp [μ]; linarith
  obtain ⟨hmono, hbij, _, hinv, _, hdata⟩ :=
    bn10_radial_inverse haX hR hμ hr hφ hp hcentre hmargin
  exact ⟨hmono, hbij, hinv, hdata⟩

/-- The one-member consequences of the BND-THMp background, cone trace,
centre normalization and strict radius margin. -/
theorem bndThmp_prescribed_radial {n : ℕ} {Λ a V₀ ε b X R : ℝ}
    {K : ℝ → ℝ} {Ωbg rbg φbg Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hε : 0 < ε) (hat : a < Elem.uEps ε) (hb : b ≤ V₀)
    (htX : Elem.uEps ε < X) (hR : 0 < R) (hreach : R < r (a, X))
    (hbg : IsDoubleNullSolution 3 Λ (B0.b0P n a V₀) Ωbg rbg φbg)
    (hbgslope : ∀ p ∈ B0.b0P n a V₀, 0 < partialV (B0.b0P n a V₀) rbg p) :
    let t := Elem.uEps ε
    let I := Icc (B0.b0VGamma n t) b
    let D := bnc04Domain a t X
    ∀ (_hchart : IsIncrDiffeoOn 4 K (invFunOn K I) I (Icc t X))
      (_hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
      (_htop : ∀ V ∈ I, r (t, K V) = (BnChainE.bndTopData (B0.b0P n a V₀) Ωbg rbg φbg ε V).1)
      (_hcentre : ∀ p ∈ D ∩ centerLine, r p = 0 ∧ partialV D r p = 1 / 2),
      (∀ p ∈ D, 0 < partialV D r p) ∧
      let A := fun v => r (a, v)
      StrictMonoOn A (Icc a X) ∧ BijOn A (Icc a X) (Icc 0 (r (a, X))) ∧
        ContDiffOn ℝ 4 (invFunOn A (Icc a X)) (Icc 0 (r (a, X))) ∧
        ContDiffOn ℝ 3 (coneDatum a a X r φ) (Icc 0 R) := by
  intro t I D hchart hsol htop hcentre
  have hmap (V : ℝ) (hV : V ∈ I) : (t, V) ∈ B0.b0P n a V₀ :=
    ⟨hat.le, Elem.uEps_neg hε, hV.1, hV.2.trans hb⟩
  have hpos := bndThmp_member_positive hΛ hat htX hchart
    (hbg.2.2.2.1.differentiableOn (by norm_num)) hmap
    (fun V hV => hbgslope _ (hmap V hV)) hsol htop hcentre
  have hbase : (a, a) ∈ D ∩ centerLine :=
    ⟨⟨le_rfl, hat.le, le_rfl, (hat.trans htX).le⟩, rfl⟩
  exact ⟨hpos, bndThmp_member_radial hat htX hR hreach hsol (hcentre _ hbase).1 hpos⟩

/-- Continue a prescribed member below the initial cone and preserve its top
trace and normalized centre. The comparison can use the member's own chart. -/
theorem bndThmp_prescribed_extension {n : ℕ} {Λ a V₀ ε b X : ℝ}
    {K : ℝ → ℝ} {Ωbg rbg φbg Ω r φ : ℝ × ℝ → ℝ}
    (hΛ : Λ < 0) (hε : 0 < ε) (hat : a < Elem.uEps ε) (hb : b ≤ V₀)
    (htX : Elem.uEps ε < X)
    (hbg : IsDoubleNullSolution 3 Λ (B0.b0P n a V₀) Ωbg rbg φbg)
    (hbgslope : ∀ p ∈ B0.b0P n a V₀, 0 < partialV (B0.b0P n a V₀) rbg p) :
    let t := Elem.uEps ε
    let I := Icc (B0.b0VGamma n t) b
    let D := bnc04Domain a t X
    let datum := fun u => (1 - ε) * phiCenterLog (Elem.b0c n) u
    ∀ (_hchart : IsIncrDiffeoOn 4 K (invFunOn K I) I (Icc t X))
      (_hsol : IsDoubleNullSolution 3 Λ D Ω r φ)
      (_htop : ∀ V ∈ I,
        let data := BnChainE.bndTopData (B0.b0P n a V₀) Ωbg rbg φbg ε V
        r (t, K V) = data.1 ∧
        Ω (t, K V) * derivWithin K I V = Real.exp data.2.1 ∧
        φ (t, K V) = data.2.2)
      (_hcentre : ∀ p ∈ D ∩ centerLine,
        r p = 0 ∧ Ω p = 1 ∧ partialV D r p = 1 / 2 ∧ φ p = datum p.1),
    ∃ σ ∈ Ioo (0 : ℝ) 1, ∃ Ωe re φe : ℝ × ℝ → ℝ,
      let De := bnc04Domain (a - σ) t X
      IsDoubleNullSolution 3 Λ De Ωe re φe ∧
      (EqOn Ωe Ω D ∧ EqOn re r D ∧ EqOn φe φ D) ∧
      (∀ p ∈ De ∩ centerLine,
        re p = 0 ∧ Ωe p = 1 ∧ partialV De re p = 1 / 2 ∧ φe p = datum p.1) ∧
      (∀ p ∈ De, p ∉ centerLine → 0 < re p) ∧
      ∀ V ∈ I,
        let data := BnChainE.bndTopData (B0.b0P n a V₀) Ωbg rbg φbg ε V
        re (t, K V) = data.1 ∧
        Ωe (t, K V) * derivWithin K I V = Real.exp data.2.1 ∧
        φe (t, K V) = data.2.2 := by
  intro t I D datum hchart hsol htop hcentre
  have htneg := Elem.uEps_neg hε
  have hmap (V : ℝ) (hV : V ∈ I) : (t, V) ∈ B0.b0P n a V₀ :=
    ⟨hat.le, htneg, hV.1, hV.2.trans hb⟩
  have hpos := bndThmp_member_positive hΛ hat htX hchart
    (hbg.2.2.2.1.differentiableOn (by norm_num)) hmap
    (fun V hV => hbgslope _ (hmap V hV)) hsol (fun V hV => (htop V hV).1)
    (fun p hp => ⟨(hcentre p hp).1, (hcentre p hp).2.2.1⟩)
  have hlog : ContDiffOn ℝ 4 (fun u : ℝ => Real.log (-u)) (Icc (a - 1) t) :=
    contDiffOn_id.neg.log (fun u hu => (neg_pos.mpr (hu.2.trans_lt htneg)).ne')
  have hdatum : ContDiffOn ℝ 4 datum (Icc (a - 1) t) :=
    contDiffOn_const.mul (contDiffOn_const.mul hlog)
  obtain ⟨σ, hσ, hσ₁, Ωe, re, φe, hext, hagree, hce, hre, hte⟩ :=
    BnChainE.bndExt_from_solution hΛ hat htX hdatum hsol
      (fun p hp => by
        obtain ⟨hr, hΩ, hv, hφ⟩ := hcentre p hp
        exact ⟨hr, hv, hΩ, hφ⟩) hpos
  refine ⟨σ, ⟨hσ, hσ₁⟩, Ωe, re, φe, hext, hagree, ?_, hre, ?_⟩
  · intro p hp
    obtain ⟨hr, hv, hΩ, hφ⟩ := hce p hp
    exact ⟨hr, hΩ, hv, hφ⟩
  · intro V hV
    obtain ⟨hΩ, hr, hφ⟩ := hte (K V) (hchart.mapsTo hV)
    rw [hΩ, hr, hφ]
    exact htop V hV

end CriticalCollapse.Cond
