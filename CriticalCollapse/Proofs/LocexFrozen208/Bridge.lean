module

public import CriticalCollapse.Section2.CenterTriangle
public import CriticalCollapse.Section2.HasCenterData
public import CriticalCollapse.Proofs.GtCt14.Constraints
public import CriticalCollapse.Proofs.LocexLean.Constraints
public import CriticalCollapse.Proofs.Loc4Thm171.DataNorms
public import CriticalCollapse.Proofs.LocPos.Positivity

/-!
# Bridges between the centre-data solution and the frozen carriers

Helper facts for the assembly of P:local-existence-at-center-proposition (arXiv v1 L.885-916;
 §§1.8, 2.8, "Back to (u,v)" and "Centre data of Def 2.4"):

* a `classUJ` solution `X = (r, ω, φ)` in `(ρ,t)` gives, in `(u,v)` with `Ω² = e^ω`, the
  frozen centre data `HasCenterData` (Definition 2.4) and, when smooth, the frozen
  `IsDoubleNullSolution k` for every `k ≥ 2`;
* the frozen hypotheses (C² solution and Definition 2.4 data) give the paper-class carrier
  of LOCEX-U.
-/

@[expose] public section

namespace CriticalCollapse.LocexFrozen208

open Set Filter Topology Loc4 CentreExt SmallSet2.Unique CriticalCollapse.GtCt14
open scoped ContDiff

/-- Restriction of the `C²` interval norm (: "‖F‖_{C²(J)} ≤ κ₂, since
`J ⊂ [u_in, u_in+ε₀]`"): the norm on `[t₀, t₀+δ']` is at most the norm on `[t₀, t₀+δ]`
for `0 < δ' ≤ δ`. -/
theorem fC2Norm_mono {t₀ δ δ' : ℝ} (hδ' : 0 < δ') (hδδ : δ' ≤ δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 F (Icc t₀ (t₀ + δ))) :
    fC2Norm t₀ δ' F ≤ fC2Norm t₀ δ F := by
  have hδ : 0 < δ := lt_of_lt_of_le hδ' hδδ
  unfold fC2Norm
  apply ENNReal.toReal_mono (Loc4Thm171.intervalCkNorm_ne_top hδ hF)
  have hsub : Icc t₀ (t₀ + δ') ⊆ Icc t₀ (t₀ + δ) := Icc_subset_Icc le_rfl (by linarith)
  have hu₁ : UniqueDiffOn ℝ (Icc t₀ (t₀ + δ')) := uniqueDiffOn_Icc (by linarith)
  have hu₂ : UniqueDiffOn ℝ (Icc t₀ (t₀ + δ)) := uniqueDiffOn_Icc (by linarith)
  unfold Flat.flatIntervalCmNorm
  refine iSup_le fun k => ?_
  refine le_iSup_of_le k ?_
  unfold Flat.flatIntervalOrderSemi
  refine iSup_le fun x => iSup_le fun hx => ?_
  refine le_iSup_of_le x (le_iSup_of_le (hsub hx) ?_)
  have hFk : ContDiffOn ℝ k.1 F (Icc t₀ (t₀ + δ)) :=
    hF.of_le (by exact_mod_cast (by omega : k.1 ≤ 2))
  have heq : iteratedDerivWithin k.1 F (Icc t₀ (t₀ + δ')) x =
      iteratedDerivWithin k.1 F (Icc t₀ (t₀ + δ)) x := by
    rw [iteratedDerivWithin_eq_iteratedFDerivWithin, iteratedDerivWithin_eq_iteratedFDerivWithin,
      iteratedFDerivWithin_subset hsub hu₁ hu₂ hFk hx]
  rw [heq]

/-- GT-CENTRE-THEOREM L.365 / (the `(ρ t data)` of a `classUJ` solution
read in `(u,v)` with `Ω² = e^ω`): the radial-form centre data of GT-14p. -/
theorem nullCentreData {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hδ : 0 < δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ) :
    GT14p2.CentreData t₀ (t₀ + δ) (fun p => Real.exp (toNullField X.2.1 p))
      (toNullField X.1) (toNullField X.2.2) F := by
  set T := centreTriangle t₀ (t₀ + δ)
  set Ω2 : ℝ × ℝ → ℝ := fun p => Real.exp (toNullField X.2.1 p)
  rcases hX with ⟨hr, hω, hφ, -, -, -, -, hc⟩
  intro t ht
  have hpT : (t, t) ∈ T := ⟨ht.1, le_rfl, ht.2⟩
  have hq : ((0 : ℝ), t) ∈ deltaJ t₀ δ := by
    refine ⟨le_rfl, by linarith, by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc (0, t) ⟨hq, rfl⟩
  have hlog : (fun q => Real.log (Ω2 q)) = toNullField X.2.1 := by
    funext q; exact Real.log_exp _
  obtain ⟨hrU, hrV⟩ := gtCt14Uniqueness_nullFirst hδ (hr.of_le (by norm_num)) hpT
  obtain ⟨hwU, hwV⟩ := gtCt14Uniqueness_nullFirst hδ (hω.of_le (by norm_num)) hpT
  obtain ⟨hfU, hfV⟩ := gtCt14Uniqueness_nullFirst hδ (hφ.of_le (by norm_num)) hpT
  have hm : rhoTMap (t, t) = (0, t) := rhoTMap_diag t
  rw [hm] at hrU hrV hwU hwV hfU hfV
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change X.1 (rhoTMap (t, t)) = 0; rw [hm, c1]
  · rw [hrU, hrV, c2]; ring
  · change Real.log (Real.exp (X.2.1 (rhoTMap (t, t)))) = 0
    rw [Real.log_exp, hm, c3]
  · rw [hlog, hwU, hwV, c4]; ring
  · change X.2.2 (rhoTMap (t, t)) = F t; rw [hm, c5]
  · rw [hfU, hfV, c6]; ring

/-- Tangential derivative along `Γ ∂_uφ + ∂_vφ = F'`): if the
diagonal trace of `f` equals `F` on `[a,b]` and `F` is differentiable at `t`, the sum of the two
within-triangle null partials at `(t,t)` is `F'(t)`. -/
theorem trace_sum_eq_deriv {a b t : ℝ} {f : ℝ × ℝ → ℝ} {F : ℝ → ℝ} (hab : a < b)
    (ht : t ∈ Icc a b) (hf : DifferentiableWithinAt ℝ f (centreTriangle a b) (t, t))
    (htr : ∀ s ∈ Icc a b, f (s, s) = F s) (hF : DifferentiableAt ℝ F t) :
    partialU (centreTriangle a b) f (t, t) + partialV (centreTriangle a b) f (t, t) =
      deriv F t := by
  set L := fderivWithin ℝ f (centreTriangle a b) (t, t)
  have hdiag : HasDerivWithinAt (fun s : ℝ => ((s, s) : ℝ × ℝ)) ((1 : ℝ), (1 : ℝ)) (Icc a b) t :=
    ((hasDerivAt_id t).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  have hmaps : MapsTo (fun s : ℝ => ((s, s) : ℝ × ℝ)) (Icc a b) (centreTriangle a b) :=
    fun s hs => ⟨hs.1, le_rfl, hs.2⟩
  have hcomp : HasDerivWithinAt (fun s => f (s, s)) (L ((1 : ℝ), (1 : ℝ))) (Icc a b) t :=
    hf.hasFDerivWithinAt.comp_hasDerivWithinAt (f := fun s : ℝ => ((s, s) : ℝ × ℝ)) t
      hdiag hmaps
  have hF' : HasDerivWithinAt (fun s => f (s, s)) (deriv F t) (Icc a b) t :=
    hF.hasDerivAt.hasDerivWithinAt.congr (fun s hs => htr s hs) (htr t ht)
  have hL : L ((1 : ℝ), (1 : ℝ)) = deriv F t := (uniqueDiffOn_Icc hab t ht).eq_deriv _ hcomp hF'
  rw [CentreExt.clm_apply_pair] at hL
  simp only [partialU, partialV]
  change L (1, 0) + L (0, 1) = deriv F t
  linarith

/-- Derivative of `e^ω` along the null partials: `∂(e^ω) = e^ω ∂ω` within `D`. -/
theorem partial_exp {D : Set (ℝ × ℝ)} {w : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p) (hw : DifferentiableWithinAt ℝ w D p) :
    partialU D (fun q => Real.exp (w q)) p = Real.exp (w p) * partialU D w p ∧
      partialV D (fun q => Real.exp (w q)) p = Real.exp (w p) * partialV D w p := by
  have h := hw.hasFDerivWithinAt.exp
  rw [DoubleNull.partialU_eq_of_hasFDerivWithinAt h hD,
    DoubleNull.partialV_eq_of_hasFDerivWithinAt h hD]
  simp [partialU, partialV]

/-- ("Centre data of Def 2.4"): a `classUJ` solution, written in
`(u,v)` with `Ω² = e^ω`, satisfies the frozen centre data of Definition 2.4 with datum `F`
(for `F` differentiable at every centre time), including `r ≥ 0` and `{r = 0} = Γ`. -/
theorem hasCenterData_of_classUJ {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ)
    (hF : ∀ t ∈ Icc t₀ (t₀ + δ), DifferentiableAt ℝ F t) :
    HasCenterData (centerTriangle t₀ (t₀ + δ)) F (fun p => Real.exp (toNullField X.2.1 p))
      (toNullField X.1) (toNullField X.2.2) := by
  have hab : t₀ < t₀ + δ := by linarith
  have hW := gtCt14_waveSystem hΛ hδ hX
  have hcd := nullCentreData hδ hX
  obtain ⟨-, -, hpos⟩ := gtCt14_constraints hΛ hδ hX
  change HasCenterData (centreTriangle t₀ (t₀ + δ)) F _ _ _
  refine ⟨fun p hp => ?_, fun p hp hdg => ?_⟩
  · by_cases h : p.1 < p.2
    · have h0 := hpos p hp h
      refine ⟨h0.le, fun hz => absurd hz h0.ne', fun hc => ?_⟩
      exact absurd (show p.1 = p.2 from hc) (ne_of_lt h)
    · have heq : p.1 = p.2 := le_antisymm hp.2.1 (not_lt.1 h)
      have hpp : p = (p.1, p.1) := Prod.ext rfl heq.symm
      have hz : toNullField X.1 p = 0 := by
        rw [hpp]; exact (hcd p.1 ⟨hp.1, heq ▸ hp.2.2⟩).1
      exact ⟨hz.ge, fun _ => (show p.1 = p.2 from heq), fun _ => hz⟩
  · set t := p.1 with htdef
    have hpp : p = (t, t) := Prod.ext rfl hdg.symm
    have ht : t ∈ Icc t₀ (t₀ + δ) := ⟨hp.1, hdg ▸ hp.2.2⟩
    rw [hpp]
    have hD := hW.uniqueDiffOn
    have hpT : (t, t) ∈ centreTriangle t₀ (t₀ + δ) := ⟨ht.1, le_rfl, ht.2⟩
    obtain ⟨-, hrv, hwu, hwv, hΩ1⟩ := GT14p2.gt14p_centre_first_jets hab hW hcd ht
    have hlog : (fun q => Real.log (Real.exp (toNullField X.2.1 q))) = toNullField X.2.1 := by
      funext q; exact Real.log_exp _
    rw [hlog] at hwu hwv
    have hwd : DifferentiableWithinAt ℝ (toNullField X.2.1) (centreTriangle t₀ (t₀ + δ)) (t, t) := by
      have hω2 : ContDiffOn ℝ 2 X.2.1 (deltaJ t₀ δ) := hX.2.1
      exact (gtCt14Uniqueness_nullRegular hω2).differentiableOn (by norm_num) _ hpT
    obtain ⟨hEu, hEv⟩ := partial_exp (hD _ hpT) hwd
    have hφd : DifferentiableWithinAt ℝ (toNullField X.2.2) (centreTriangle t₀ (t₀ + δ)) (t, t) :=
      hW.contDiffOn_φ.differentiableOn (by norm_num) _ hpT
    have hsum := trace_sum_eq_deriv hab ht hφd (fun s hs => (hcd s hs).2.2.2.2.1) (hF t ht)
    have hdiff := (hcd t ht).2.2.2.2.2
    refine ⟨hrv, (hcd t ht).2.2.2.2.1, by linarith, by linarith, hΩ1, ?_, ?_⟩
    · rw [hEu, hwu, mul_zero]
    · rw [hEv, hwv, mul_zero]

/-- A smooth `classUJ` solution, written in `(u,v)` with `Ω² = e^ω`, is a frozen
`IsDoubleNullSolution k` on the closed centre triangle for every `k ≥ 2` ("Back to (u,v)": the three wave equations by the `(ρ,t)` reformulation and the two
Raychaudhuri equations from the propagated constraints, GT-14p#constraints-and-rc). -/
theorem isDoubleNullSolution_of_classUJ {Λ t₀ δ : ℝ} {F : ℝ → ℝ} (hΛ : Λ < 0) (hδ : 0 < δ)
    {X : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} (hX : X ∈ classUJ Λ F t₀ δ)
    (hsm : ContDiffOn ℝ ∞ X.1 (deltaJ t₀ δ) ∧ ContDiffOn ℝ ∞ X.2.1 (deltaJ t₀ δ) ∧
      ContDiffOn ℝ ∞ X.2.2 (deltaJ t₀ δ)) :
    ∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (centerTriangle t₀ (t₀ + δ))
      (fun p => Real.exp (toNullField X.2.1 p)) (toNullField X.1) (toNullField X.2.2) := by
  have hab : t₀ < t₀ + δ := by linarith
  have hW := gtCt14_waveSystem hΛ hδ hX
  have hcd := nullCentreData hδ hX
  obtain ⟨-, -, h2⟩ := LocexLean.localExistenceAtCenter_constraintsPropagationReduction hab hW hcd
  obtain ⟨-, hD, -, -, -, hpos, heq⟩ := h2
  intro k hk
  have hreg : ∀ n : ℕ, ∀ f : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ f (deltaJ t₀ δ) →
      ContDiffOn ℝ n (toNullField f) (centreTriangle t₀ (t₀ + δ)) := fun n f hf =>
    gtCt14Uniqueness_nullRegular (hf.of_le (by exact_mod_cast le_top))
  exact ⟨hk, hD, (hreg k _ hsm.2.1).exp, hreg (k + 1) _ hsm.1, hreg k _ hsm.2.2, hpos, heq⟩

/-- Centre normalization (arXiv v1 L.868-871) from the frozen Definition 2.4 data:
`{r = 0} ∩ D = D ∩ Γ` and `∂_v r = 1/2` on `Γ ∩ D`. -/
theorem isCenterNormalized_of_hasCenterData {D : Set (ℝ × ℝ)} {φΓ : ℝ → ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : HasCenterData D φΓ Ω2 r φ) : Model2.IsCenterNormalized D r := by
  refine ⟨?_, fun u hu => (h.2 (u, u) hu rfl).1⟩
  ext p
  constructor
  · rintro ⟨hp, hz⟩
    exact ⟨hp, ((h.1 p hp).2).1 hz⟩
  · rintro ⟨hp, hc⟩
    exact ⟨hp, ((h.1 p hp).2).2 hc⟩

/-- The paper's centre-data clause (L.813-818) in the landed `Model2` form, from the frozen
Definition 2.4 data and smoothness of `φΓ` at every centre time of `D`. -/
theorem model2HasCenterData_of_hasCenterData {D : Set (ℝ × ℝ)} {φΓ : ℝ → ℝ}
    {Ω2 r φ : ℝ × ℝ → ℝ} (h : HasCenterData D φΓ Ω2 r φ)
    (hsm : ∀ u : ℝ, (u, u) ∈ D → ContDiffAt ℝ ∞ φΓ u) : Model2.HasCenterData D Ω2 φ φΓ := by
  intro u hu
  obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := h.2 (u, u) hu rfl
  refine ⟨hsm u hu, h1, ?_, ?_, h4, h5, h6⟩
  · rw [h2]; ring
  · rw [h3]; ring

end CriticalCollapse.LocexFrozen208
