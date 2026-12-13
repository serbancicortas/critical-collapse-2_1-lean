module

public import CriticalCollapse.Proofs.P66ExtA.FullNativeRegularity
public import CriticalCollapse.Proofs.P66ExtA.NativePrescribedCoverage
public import CriticalCollapse.Proofs.CondP_main_noncollapsing_proposition.RegionalCoverage
public import CriticalCollapse.Proofs.CondP_exterior_region_epsilon_proposition.Geometry
public import CriticalCollapse.Proofs.BnChainA.CoordinateInverse
public import CriticalCollapse.Proofs.P66ExtB.IntegralCoordinate
public import CriticalCollapse.Proofs.NonColl.PhysicalBondiCharts

@[expose] public section

namespace CriticalCollapse.Cond

open Set DoubleNull Geom LocRi191 P66ExtA

set_option autoImplicit false

/-- On the corrected background terminal ray, the integral chart and its
Jacobian follow directly from the positive radius slope and the background
solution. The perturbed seam is interior to that ray. -/
theorem mainNoncollapsing_integralChart
    {Λ t A L V₀ c ε : ℝ} {P : Set (ℝ × ℝ)}
    (ht : t < 0) (hA : A < L) (hL : L < 0) (hV : 0 < V₀)
    {Ω r φ : ℝ × ℝ → ℝ} (hSol : IsDoubleNullSolution 3 Λ P Ω r φ)
    (hRay : MapsTo (fun V => (t, V)) (Icc A V₀) P)
    (hSlope : ∀ p ∈ P, 0 < partialV P r p) :
    let I := Icc L V₀
    let F := tildeVMap P c t ε Ω r
    let g := fun V => (2 * |t| ^ (c ^ 2) / Gt36.bondiGamma P Ω r (t, V)) ^ (ε * (2 - ε))
    IsIncrDiffeoOn 4 F (Function.invFunOn F I) I (Icc (F L) (F V₀)) ∧
    (∀ V ∈ I, derivWithin F I V = g V) ∧ HasDerivAt F (g L) L ∧ F 0 = 0 := by
  intro I F g
  let J := Icc A V₀
  have hΓ : ContDiffOn ℝ 3 (fun V => Gt36.bondiGamma P Ω r (t, V)) J :=
    (hSol.2.2.1.div (Calc.contDiffOn_partialV hSol.2.1 hSol.2.2.2.1)
      (fun q hq => (hSlope q hq).ne')).comp (by fun_prop) hRay
  have hΓpos (V : ℝ) (hV : V ∈ J) : 0 < Gt36.bondiGamma P Ω r (t, V) :=
    div_pos (hSol.2.2.2.2.2.1 _ (hRay hV)) (hSlope _ (hRay hV))
  have hb (V : ℝ) (hV : V ∈ J) : 0 < 2 * |t| ^ (c ^ 2) / Gt36.bondiGamma P Ω r (t, V) :=
    div_pos (mul_pos two_pos (Real.rpow_pos_of_pos (abs_pos.mpr ht.ne) _)) (hΓpos V hV)
  have hg : ContDiffOn ℝ 3 g J :=
    (contDiffOn_const.div hΓ (fun V hV => (hΓpos V hV).ne')).rpow_const_of_ne
      (fun V hV => (hb V hV).ne')
  obtain ⟨_, _, _, hF, _, _, _, _, hDer, _⟩ :=
    P66ExtB.integralCoordinate_chart (hA.trans hL).le hV hg
      (fun V hV => Real.rpow_pos_of_pos (hb V hV) _)
  have hLV : L < V₀ := hL.trans hV
  have hSub : I ⊆ J := Icc_subset_Icc_left hA.le
  have hDer' (V : ℝ) (hV : V ∈ I) : derivWithin F I V = g V := by
    have hd := ((hF.differentiableOn (by norm_num) V (hSub hV)).hasDerivWithinAt.mono hSub)
    exact (hd.derivWithin (uniqueDiffOn_Icc hLV V hV)).trans (hDer V (hSub hV))
  obtain ⟨hIso, _, _, _⟩ := BnChainA.bnc01_compact_diffeomorphism hLV (hF.mono hSub)
    (fun V hV => hDer' V hV ▸ Real.rpow_pos_of_pos (hb V (hSub hV)) _)
  have hAtL : L ∈ J := ⟨hA.le, hLV.le⟩
  have hOrd := (hF.differentiableOn (by norm_num) L hAtL).hasDerivWithinAt.hasDerivAt
    (Filter.mem_of_superset (Ioo_mem_nhds hA hLV) Ioo_subset_Icc_self)
  rw [hDer L hAtL] at hOrd
  exact ⟨hIso, hDer', hOrd, by simp [F, tildeVMap]⟩

/-- The frozen upper domain is the full closed rectangle in the integral
coordinate. The negative strip and the exterior share the edge at zero. -/
theorem mainNoncollapsing_upperDomain {a t L V₀ : ℝ} {F Fi : ℝ → ℝ}
    (hL : L < 0) (hV : 0 < V₀) (hZero : F 0 = 0)
    (hF : IsIncrDiffeoOn 4 F Fi (Icc L V₀) (Icc (F L) (F V₀))) :
    ((fun p : ℝ × ℝ => (p.1, F p.2)) '' {p | a ≤ p.1 ∧ p.1 ≤ t ∧ L ≤ p.2 ∧ p.2 ≤ 0}) ∪
      {p | a ≤ p.1 ∧ p.1 ≤ t ∧ 0 ≤ p.2 ∧ p.2 ≤ F V₀} =
    kR a t (F L) (F V₀) := by
  have hAtZero : (0 : ℝ) ∈ Icc L V₀ := ⟨hL.le, hV.le⟩
  have hAtL : L ∈ Icc L V₀ := ⟨le_rfl, hL.le.trans hV.le⟩
  have hLo : F L < 0 := hZero ▸ hF.strictMonoOn hAtL hAtZero hL
  apply Subset.antisymm
  · rintro _ (⟨p, hp, rfl⟩ | hp)
    · rcases hp with ⟨ha, ht, hLeft, hRight⟩
      exact ⟨⟨ha, ht⟩, hF.mapsTo ⟨hLeft, hRight.trans hV.le⟩⟩
    · exact ⟨⟨hp.1, hp.2.1⟩, hLo.le.trans hp.2.2.1, hp.2.2.2⟩
  · intro p hp
    rcases le_total p.2 0 with h | h
    · have hInv := hF.mapsTo_inv hp.2
      have hOld : Fi p.2 ≤ 0 := by
        by_contra! hLt
        exact h.not_gt (by
          simpa only [hZero, hF.rightInvOn hp.2] using hF.strictMonoOn hAtZero hInv hLt)
      exact Or.inl ⟨(p.1, Fi p.2), ⟨hp.1.1, hp.1.2, hInv.1, hOld⟩,
        Prod.ext rfl (hF.rightInvOn hp.2)⟩
    · exact Or.inr ⟨hp.1.1, hp.1.2, h, hp.2.2⟩

/-- Restrict the native development above the perturbed seam, then change
coordinates once on the entire closed upper rectangle. Positivity and
the Bondi jets hold at its boundary as well as in its interior. -/
theorem mainNoncollapsing_upperSolution
    {Λ a t L V₀ : ℝ} (hat : a < t) (hV : L < V₀)
    {F Fi K Ki : ℝ → ℝ}
    (hF : IsIncrDiffeoOn 4 F Fi (Icc L V₀) (Icc (F L) (F V₀)))
    (hK : IsIncrDiffeoOn 4 K Ki (Icc L V₀) (Icc (K L) (K V₀)))
    (htK : t < K L)
    {centre : ℝ → ℝ} {Ωd rd φd : ℝ × ℝ → ℝ}
    (d : BackwardDevelopment 3 Λ (kM a t (K V₀)) (dataM a t (K V₀))
      centerLine centre Ωd rd φd)
    (hDomain : d.domain = kM a t (K V₀))
    (hSlope : ∀ p ∈ d.domain, 0 < partialV d.domain d.radius p) :
    let H := K ∘ Fi
    let I := Icc (F L) (F V₀)
    let Q := kR a t (F L) (F V₀)
    let Ω := outgoingChartLapse I H d.lapse
    let r := outgoingChartField H d.radius
    let φ := outgoingChartField H d.scalar
    IsDoubleNullSolution 3 Λ Q Ω r φ ∧
    (∀ p ∈ Q, 0 < r p ∧ 0 < partialV Q r p) ∧
    ∀ p ∈ Q,
      let q := (p.1, H p.2)
      let D := d.domain
      let Dr := BdBondi.radial D d.radius
      let dr := BdBondi.radial Q r
      (∀ j ≤ 3,
        (dr^[j] (Gt36.bondiGamma Q Ω r)) p = (Dr^[j] (Gt36.bondiGamma D d.lapse d.radius)) q ∧
        (dr^[j] (Gt36.bondiGammabar Q r)) p = (Dr^[j] (Gt36.bondiGammabar D d.radius)) q ∧
        (dr^[j] φ) p = (Dr^[j] d.scalar) q) ∧
      ∀ j ≤ 2, (dr^[j] (partialU Q φ)) p = (Dr^[j] (partialU D d.scalar)) q := by
  intro H I Q Ω r φ
  have hLeft : H (F L) = K L := congrArg K (hF.leftInvOn ⟨le_rfl, hV.le⟩)
  have hRight : H (F V₀) = K V₀ := congrArg K (hF.leftInvOn ⟨hV.le, le_rfl⟩)
  have hW : F L < F V₀ := hF.strictMonoOn ⟨le_rfl, hV.le⟩ ⟨hV.le, le_rfl⟩ hV
  have hH : IsIncrDiffeoOn 4 H (F ∘ Ki) I (Icc (K L) (K V₀)) :=
    exteriorOutgoingChart_compose hF hK
  have hSolution : IsDoubleNullSolution 3 Λ Q Ω r φ := by
    rw [← hLeft, ← hRight] at hH
    have hEq : t < H (F L) := hLeft.symm ▸ htK
    have pull {X : ℝ} (hTop : H (F V₀) = X)
        (e : BackwardDevelopment 3 Λ (kM a t X) (dataM a t X) centerLine centre Ωd rd φd)
        (he : e.domain = kM a t X) :
        IsDoubleNullSolution 3 Λ Q (outgoingChartLapse I H e.lapse)
          (outgoingChartField H e.radius) (outgoingChartField H e.scalar) := by
      subst X
      exact exteriorFullChart_solution_of_native hat hW hH hEq.le e he
    exact pull hRight d hDomain
  have hMap : MapsTo (fun p : ℝ × ℝ => (p.1, H p.2)) Q d.domain := by
    intro p hp
    have hw := hH.mapsTo hp.2
    exact hDomain.symm ▸ ⟨hp.1.1, hp.1.2, hp.1.2.trans (htK.le.trans hw.1), hw.2⟩
  have hJac (w : ℝ) (hw : w ∈ I) := hH.derivWithin_pos (by norm_num) hw
  have hJets := NonColl.mainNoncollapsingProposition_bondiJets_inOutgoingChart
    hSolution.2.1 (show MapsTo Prod.snd Q I from fun _ hp => hp.2)
    (hH.contDiffOn.differentiableOn (by norm_num)) (fun w hw => (hJac w hw).ne')
    hMap d.solution hSlope
  refine ⟨hSolution, ?_, hJets⟩
  intro p hp
  have hp' := hMap hp
  have hPos := d.positive _ hp' (ne_of_lt (hp.1.2.trans_lt (htK.trans_le (hH.mapsTo hp.2).1)))
  have hΓ := ((hJets p hp).1 0 (by omega)).1
  change Ω p / partialV Q r p = d.lapse (p.1, H p.2) / partialV d.domain d.radius (p.1, H p.2) at hΓ
  have hRatio := hΓ.symm ▸ div_pos (d.solution.2.2.2.2.2.1 _ hp') (hSlope _ hp')
  rcases div_pos_iff.mp hRatio with h | h
  · exact ⟨hPos, h.2⟩
  · exact ((hSolution.2.2.2.2.2.1 _ hp).not_gt h.1).elim

/-- The integral change of coordinates divides the prescribed native
terminal lapse density by its outgoing Jacobian. -/
theorem mainNoncollapsing_upperTerminalTrace
    {t L V₀ c ε : ℝ} (ht : t < 0)
    {F Fi K J : ℝ → ℝ}
    (hF : IsIncrDiffeoOn 4 F Fi (Icc L V₀) (Icc (F L) (F V₀)))
    (hK : ∀ V, HasDerivAt K (J V) V)
    {P : Set (ℝ × ℝ)} {Ωb rb φb Ω r φ : ℝ × ℝ → ℝ}
    (hBg : ∀ V ∈ Icc L V₀, 0 < Ωb (t, V) ∧ 0 < partialV P rb (t, V))
    (hJac : ∀ V ∈ Icc L V₀, derivWithin F (Icc L V₀) V =
      (2 * |t| ^ (c ^ 2) / Gt36.bondiGamma P Ωb rb (t, V)) ^ (ε * (2 - ε)))
    (hTrace : ∀ V ∈ Icc L V₀,
      r (t, K V) = rb (t, V) ∧ φ (t, K V) = (1 - ε) * φb (t, V) ∧
      Ω (t, K V) * J V = (2 : ℝ) ^ (ε * (2 - ε)) *
        (Gt36.bondiGamma P Ωb rb (t, V)) ^ ((1 - ε) ^ 2) * partialV P rb (t, V)) :
    let H := K ∘ Fi
    let I := Icc (F L) (F V₀)
    ∀ V ∈ Icc L V₀,
      outgoingChartField H r (t, F V) = rb (t, V) ∧
      outgoingChartField H φ (t, F V) = (1 - ε) * φb (t, V) ∧
      outgoingChartLapse I H Ω (t, F V) =
        |t| ^ (-(ε * c ^ 2 * (2 - ε))) * Ωb (t, V) := by
  intro H I V hV'
  have hw := hF.mapsTo hV'
  have hi := hF.leftInvOn hV'
  have hPoint : H (F V) = K V := congrArg K hi
  obtain ⟨hr, hφ, hΩ⟩ := hTrace V hV'
  refine ⟨(congrArg (fun w => r (t, w)) hPoint).trans hr,
    (congrArg (fun w => φ (t, w)) hPoint).trans hφ, ?_⟩
  have hBack := (hF.contDiffOn_inv.differentiableOn (by norm_num) _ hw).hasDerivWithinAt
  have hKd : HasDerivAt K (J V) (Fi (F V)) := hi.symm ▸ hK V
  have hDer := (hKd.comp_hasDerivWithinAt (F V) hBack).derivWithin (hF.uniqueDiffOn' _ hw)
  have hInv := hF.derivWithin_inv_mul (by norm_num) hV'
  let g := Gt36.bondiGamma P Ωb rb (t, V)
  let x := |t|
  let e := ε * (2 - ε)
  let s := partialV P rb (t, V)
  have hx : 0 < x := abs_pos.mpr ht.ne
  have hs : 0 < s := (hBg V hV').2
  have hg : 0 < g := div_pos (hBg V hV').1 hs
  have hgs : g * s = Ωb (t, V) := div_mul_cancel₀ _ hs.ne'
  have hPow : 0 < (2 * x ^ (c ^ 2) / g) ^ e :=
    Real.rpow_pos_of_pos (div_pos (mul_pos two_pos (Real.rpow_pos_of_pos hx _)) hg) _
  change derivWithin Fi I (F V) * derivWithin F (Icc L V₀) V = 1 at hInv
  rw [hJac V hV'] at hInv
  change Ω (t, H (F V)) * derivWithin H I (F V) = x ^ _ * Ωb (t, V)
  rw [hPoint, hDer]
  apply (mul_right_cancel₀ hPow.ne')
  calc
    _ = Ω (t, K V) * J V := by
      rw [mul_assoc, mul_assoc, hInv, mul_one]
    _ = (2 : ℝ) ^ e * g ^ ((1 - ε) ^ 2) * s := hΩ
    _ = _ := by
      have he : (1 - ε) ^ 2 = 1 - e := by dsimp [e]; ring
      have hExp : -(ε * c ^ 2 * (2 - ε)) = -(c ^ 2 * e) := by dsimp [e]; ring
      rw [he, hExp, Real.rpow_sub hg, Real.rpow_one,
        Real.rpow_neg hx.le, Real.div_rpow (by positivity : 0 ≤ 2 * x ^ (c ^ 2)) hg.le,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.rpow_nonneg hx.le _),
        ← Real.rpow_mul hx.le, ← hgs]
      have hxp : x ^ (c ^ 2 * e) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
      have hgp : g ^ e ≠ 0 := (Real.rpow_pos_of_pos hg _).ne'
      field_simp

end CriticalCollapse.Cond
