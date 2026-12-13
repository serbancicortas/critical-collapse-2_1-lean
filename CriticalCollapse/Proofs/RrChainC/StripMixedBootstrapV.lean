module

public import CriticalCollapse.Proofs.RrChainC.StripMixedChart
public import CriticalCollapse.Proofs.RrChainC.StripFunctionalsContinuity

@[expose] public section
namespace CriticalCollapse.RrChainC
open Set Geom LocRi191 Gcc258 DoubleNull Rrx294

/-- Graph node STRIP2-B (STRIP2-CLOSE §2.10): transfer the physical-V
functionals to the maximal mixed development. The closed-strip solution
and improved estimates follow from the seam bound and the analytic
improvement on backward-past test sets. The lapse bound in the global
chart uses a positive minimum of the chart Jacobian on the closed strip,
which is allowed to depend on the fixed cone in the continuation step. -/
theorem strip2B_mixedBootstrapInV {Λ uIn uEnd X2 η VEnd a b d1 d2 z M C : ℝ}
    (hΛ : Λ < 0) (hEnd : uEnd < 0) (hV : VEnd < 0)
    (hb : 0 ≤ b) (hM : 0 < M) (ha : 0 ≤ a) (hC : 0 ≤ C) (huIn : -1 ≤ uIn)
    {aCentre : ℝ → ℝ} {XL : ℝ → ℝ × ℝ × ℝ} {Ωc rc φc : ℝ × ℝ → ℝ}
    (hdata : MixedData 3 Λ uIn uEnd X2 η aCentre XL Ωc rc φc)
    (d : BackwardDevelopment 3 Λ (kM uIn uEnd X2) (dataM uIn uEnd X2)
      centerLine aCentre (fun p => Real.exp (mixedDatum uEnd aCentre XL p).2.1)
        (fun p => (mixedDatum uEnd aCentre XL p).1) (fun p => (mixedDatum uEnd aCentre XL p).2.2))
    (hmax : IsMaximalBackwardDevelopment d)
    {χ χi : ℝ → ℝ}
    (hseam : uEnd < χ VEnd) (htop : χ 0 ≤ X2)
    (hχ : IsIncrDiffeoOn 4 χ χi (Icc VEnd 0) (Icc (χ VEnd) (χ 0)))
    (hKnown : kM uIn uEnd X2 ∩ {p : ℝ × ℝ | p.2 ≤ χ VEnd} ⊆ d.domain)
    {gEnd rVEnd : ℝ → ℝ} :
    let F := fun p : ℝ × ℝ => (p.1, χ p.2)
    let R := strip2 uIn uEnd VEnd
    let D := R ∩ F ⁻¹' d.domain
    let Ω := fun p => d.lapse (F p) * derivWithin χ (Icc VEnd 0) p.2
    let r := d.radius ∘ F
    let φ := d.scalar ∘ F
    let Q := stripBootstrapFunctionals D uEnd VEnd Λ a b d1 d2 z M Ω r φ gEnd rVEnd
    (∀ p ∈ D, 0 < partialV D r p) →
    (∀ v ∈ Icc VEnd 0, gEnd v = Ω (uEnd,v)/partialV D r (uEnd,v) ∧
        rVEnd v = partialV D r (uEnd,v)) →
    (∀ s, (s,VEnd) ∈ D → ∀ i, Q i (s,VEnd) ≤ 1) →
    (∀ S ⊆ D, (∀ p ∈ S, Icc p.1 uEnd ×ˢ Icc VEnd p.2 ⊆ S) →
      (∀ p ∈ S, ∀ i, Q i p ≤ 1) →
      ∀ p ∈ S, (∀ i, Q i p ≤ 1/2) ∧ |p.1|/4 ≤ r p ∧ |Ω p| ≤ C*|p.1|^a) →
    R ⊆ F ⁻¹' d.domain ∧ IsDoubleNullSolution 3 Λ R Ω r φ ∧
      ∀ p ∈ R, (0 < r p ∧ 0 < Ω p/partialV R r p ∧ 0 < partialV R r p) ∧
      ∀ i, stripBootstrapFunctionals R uEnd VEnd Λ a b d1 d2 z M Ω r φ gEnd rVEnd i p ≤ 1/2 := by
  intro F R D Ω r φ Q hrV hOutData hEdge hImprove
  let K := kM uIn uEnd X2
  let P0 := K ∩ {p : ℝ × ℝ | p.2 ≤ χ VEnd}
  let P := K ∩ {p : ℝ × ℝ | p.2 ≤ χ 0}
  let Rχ := Icc uIn uEnd ×ˢ Icc (χ VEnd) (χ 0)
  let G := fun p : ℝ × ℝ => (p.1,χi p.2)
  have hχlt := hχ.strictMonoOn (left_mem_Icc.mpr hV.le) (right_mem_Icc.mpr hV.le) hV
  have hRK : Rχ ⊆ K := fun p hp =>
    ⟨hp.1.1,hp.1.2,hp.1.2.trans (hseam.le.trans hp.2.1),hp.2.2.trans htop⟩
  have hGF (p : ℝ × ℝ) (hp : p ∈ R) : G (F p) = p :=
    Prod.ext rfl (hχ.leftInvOn hp.2.2)
  have hFG (p : ℝ × ℝ) (hp : p ∈ Rχ) : F (G p) = p :=
    Prod.ext rfl (hχ.rightInvOn hp.2)
  have hMap (p : ℝ × ℝ) (hp : p ∈ R) : F p ∈ Rχ :=
    ⟨⟨hp.1,hp.2.1⟩,hχ.mapsTo hp.2.2⟩
  have hMapInv (p : ℝ × ℝ) (hp : p ∈ Rχ) : G p ∈ R :=
    ⟨hp.1.1,hp.1.2,hχ.mapsTo_inv hp.2⟩
  have hInvD : MapsTo G (d.domain ∩ Rχ) D := by
    intro p hp
    exact ⟨hMapInv p hp.2,by change F (G p) ∈ d.domain; rw [hFG p hp.2]; exact hp.1⟩
  obtain ⟨hs,hcl,hpast,hOut,hpos,_⟩ :=
    strip2B_mixedChart d hdata.u_lt hV hseam htop hχ
  have hs2 := gtContU_solution_two hs
  have hQ := strip2B_functionalsContinuous (a := a) (d1 := d1) (d2 := d2) (z := z)
    hEnd hb hM hs2 inter_subset_left hpast hOut hrV hOutData
  let q := fun (i : Fin 4) (p : ℝ × ℝ) => Q i (G p)
  have hq (i : Fin 4) : ContinuousOn (q i) (d.domain ∩ Rχ) := by
    have hGc : ContinuousOn G (d.domain ∩ Rχ) :=
      continuous_fst.continuousOn.prodMk (hχ.contDiffOn_inv.continuousOn.comp
        continuous_snd.continuousOn (fun _ hp => hp.2.2))
    exact (hQ i).comp hGc hInvD
  have hEdgeχ (i : Fin 4) (p : ℝ × ℝ) (hp : p ∈ Rχ) (h : p.2 = χ VEnd) :
      q i p ≤ 1 := by
    have hp0 : p ∈ P0 := ⟨hRK hp,h.le⟩
    have hx : χi p.2 = VEnd := h ▸ hχ.leftInvOn (left_mem_Icc.mpr hV.le)
    have hGp : G p = (p.1,VEnd) := Prod.ext rfl hx
    have hGD := hInvD (show p ∈ d.domain ∩ Rχ from ⟨hKnown hp0,hp⟩)
    rw [hGp] at hGD
    simpa only [q,hGp] using hEdge p.1 hGD i
  let J := fun v => derivWithin χ (Icc VEnd 0) v
  have hJc : ContinuousOn J (Icc VEnd 0) :=
    hχ.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc hV) (by norm_num)
  obtain ⟨v₀,hv₀,hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨VEnd,left_mem_Icc.mpr hV.le⟩ hJc
  have hJ₀ : 0 < J v₀ := hχ.derivWithin_pos (by norm_num) hv₀
  have hImpχ (H : Set (ℝ × ℝ)) (_ : IsCompact H) (hH : IsBPast K H)
      (_ : P0 ⊆ H) (hsub : H ⊆ d.domain ∩ P)
      (hboot : ∀ i, ∀ p ∈ H ∩ Rχ, q i p ≤ 1) :
      (∀ i, ∀ p ∈ H ∩ Rχ, q i p ≤ 1/2) ∧
      ∀ p ∈ H ∩ Rχ, |uEnd|/4 ≤ d.radius p ∧ d.lapse p ≤ C/J v₀ := by
    let S := R ∩ F ⁻¹' H
    have hSD : S ⊆ D := fun p hp => ⟨hp.1,(hsub hp.2).1⟩
    have hSP : ∀ p ∈ S, Icc p.1 uEnd ×ˢ Icc VEnd p.2 ⊆ S :=
      strip2B_mixedPastRectangle hχ.strictMonoOn.monotoneOn hseam.le hH
    have hSQ (p : ℝ × ℝ) (hp : p ∈ S) (i : Fin 4) : Q i p ≤ 1 := by
      simpa only [q,hGF p hp.1] using hboot i (F p) ⟨hp.2,hMap p hp.1⟩
    have hS := hImprove S hSD hSP hSQ
    have hGS (p : ℝ × ℝ) (hp : p ∈ H ∩ Rχ) : G p ∈ S :=
      ⟨hMapInv p hp.2, by change F (G p) ∈ H; rw [hFG p hp.2]; exact hp.1⟩
    refine ⟨fun i p hp => (hS _ (hGS p hp)).1 i,?_⟩
    intro p hp
    obtain ⟨_,hRadius,hLapse⟩ := hS _ (hGS p hp)
    have hpNeg := hp.2.1.2.trans_lt hEnd
    have hpU : |p.1| ≤ 1 := by rw [abs_of_neg hpNeg]; linarith only [huIn,hp.2.1.1]
    have hULe : |uEnd| ≤ |p.1| := by rw [abs_of_neg hpNeg,abs_of_neg hEnd]; linarith only [hp.2.1.2]
    have hJ : J v₀ ≤ J (G p).2 := hmin (hχ.mapsTo_inv hp.2.2)
    change |p.1|/4 ≤ d.radius (F (G p)) at hRadius
    change |d.lapse (F (G p))*J (G p).2| ≤ C*|p.1|^a at hLapse
    rw [hFG p hp.2] at hRadius hLapse
    have hΩp := d.solution.2.2.2.2.2.1 p (hsub hp.1).1
    refine ⟨(div_le_div_of_nonneg_right hULe (by norm_num)).trans hRadius,
      (le_div_iff₀ hJ₀).mpr ?_⟩
    calc
      d.lapse p*J v₀ ≤ d.lapse p*J (G p).2 := mul_le_mul_of_nonneg_left hJ hΩp.le
      _ ≤ |d.lapse p*J (G p).2| := le_abs_self _
      _ ≤ C*|p.1|^a := hLapse
      _ ≤ C := by
        have hpow := Real.rpow_le_rpow (abs_nonneg p.1) hpU ha
        simpa only [Real.one_rpow,mul_one] using mul_le_mul_of_nonneg_left hpow hC
  have hclose := strip2B_mixedContinuation hΛ hseam hχlt htop hdata d hmax q
    (div_pos (abs_pos.mpr hEnd.ne) (by norm_num) : 0 < |uEnd|/4) hKnown hq hEdgeχ hImpχ
  have hRD : R ⊆ F ⁻¹' d.domain := fun p hp => hclose.1 (hMap p hp)
  have hEq : D = R := inter_eq_left.mpr hRD
  refine ⟨hRD,hEq ▸ hs,?_⟩
  intro p hp
  have hpD : p ∈ D := ⟨hp,hRD hp⟩
  have hRpos := hpos p hpD
  have hRVpos := hrV p hpD
  have hΩpos := hs.2.2.2.2.2.1 p hpD
  have hImproved : ∀ i, Q i p ≤ 1/2 := by
    intro i
    simpa only [q,hGF p hp] using hclose.2.2 i (F p) (hMap p hp)
  have hRVposR : 0 < partialV R r p := hEq ▸ hRVpos
  refine ⟨⟨hRpos,div_pos hΩpos hRVposR,hRVposR⟩,?_⟩
  intro i
  have hi := hImproved i
  change stripBootstrapFunctionals D uEnd VEnd Λ a b d1 d2 z M Ω r φ gEnd rVEnd i p ≤ 1/2 at hi
  rwa [hEq] at hi

end CriticalCollapse.RrChainC
