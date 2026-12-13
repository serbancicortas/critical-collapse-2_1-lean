module

public import CriticalCollapse.Proofs.CondCOV_NEGFAM.PhysicalFamily
public import CriticalCollapse.Proofs.CondCOV_NEGFAM.RestrictedBackground
public import CriticalCollapse.Proofs.Model2.DiffeoOf
public import CriticalCollapse.Proofs.BnChainB.EqualRadius
public import CriticalCollapse.Proofs.B0ChainB.Chain
public import CriticalCollapse.Proofs.Skel.BN_THM

@[expose] public section

namespace CriticalCollapse.Cond

open Set Function B0 B0x287 B0ChainB BnChainA BnChainB BnChainC DoubleNull Elem FrontierBP Geom

set_option autoImplicit false
set_option maxRecDepth 4096

/-- Positive slope on the closed retained cone gives a C⁴ inverse and a C³
inverse-radius scalar datum on its entire attained radius interval. -/
theorem COV_NEGFAM_radial_datum {u t X Λ : ℝ} {Ω r φ : ℝ × ℝ → ℝ}
    (hut : u < t) (htX : t < X) (hSol : IsDoubleNullSolution 3 Λ (kM u t X) Ω r φ)
    (hZero : r (u,u) = 0) (hSlope : ∀ v ∈ Icc u X, 0 < partialV (kM u t X) r (u,v)) :
    let I := Icc u X
    let R := fun v => r (u,v)
    let J := Icc 0 (R X)
    IsIncrDiffeoOn 4 R (invFunOn R I) I J ∧ ContDiffOn ℝ 3 (coneDatum u u X r φ) J := by
  intro I R J
  have hLine (v : ℝ) (hv : v ∈ I) : (u,v) ∈ kM u t X := ⟨le_rfl,hut.le,hv⟩
  have hr : ContDiffOn ℝ 4 R I :=
    hSol.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hLine
  have hφ : ContDiffOn ℝ 3 (fun v => φ (u,v)) I :=
    hSol.2.2.2.2.1.comp (contDiffOn_const.prodMk contDiffOn_id) hLine
  have huX := hut.trans htX
  have hDeriv (v : ℝ) (hv : v ∈ I) : 0 < derivWithin R I v := by
    rw [(GammaCe.trace_hasDerivWithinAt hLine
      (hSol.2.2.2.1.differentiableOn (by norm_num) _ (hLine v hv))).derivWithin
      (uniqueDiffOn_Icc huX v hv)]
    exact hSlope v hv
  have hd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos ordConnected_Icc
    ⟨u,⟨le_rfl,huX.le⟩,X,⟨huX.le,le_rfl⟩,huX.ne⟩ hr (by norm_num) hDeriv
  have hImage : R '' I = J := by
    rw [hr.continuousOn.image_Icc_of_monotoneOn huX.le hd.strictMonoOn.monotoneOn]
    change Icc (r (u,u)) (R X) = Icc 0 (R X)
    rw [hZero]
  rw [hImage] at hd
  exact ⟨hd,hφ.comp (hd.contDiffOn_inv.of_le (by norm_num)) hd.mapsTo_inv⟩

/-- The full-triangle developments and both endpoint errors on the original
family when the exterior comparison reaches its physical cut. An endpoint
estimate alone suffices for strict reach after shrinking the parameter interval. -/
theorem COV_NEGFAM_developments (h₆ : Skel.COV_V6) (hBN : Skel.BN_THM)
    (Λ : ℝ) (hΛ : Λ < 0) (n : ℕ) (hn : 4 ≤ n) :
    ∃ η ∈ Ioc (0:ℝ) (min (1/(4*(n:ℝ))) ((2-alphaC (b0c n))/4)),
    ∃ A > (0:ℝ), ∀ κ CE CI : ℝ, ∃ U ∈ Ioo (0:ℝ) 1, ∃ W > (0:ℝ),
    ∀ a ∈ Ico (-U) (0:ℝ), ∀ V₀ ∈ Ioc (0:ℝ) W, ∀ Ωb rb φb : ℝ × ℝ → ℝ,
    IsB0Background n Λ κ CE CI a V₀ Ωb rb φb →
    let q := b0c n^2
    let S := min (min 1 (κ/(2*CE)) * (4:ℝ)^(-(q+2)) * V₀/2) V₀
    ∀ u ∈ Ioo a 0, ∃ Cd > (0:ℝ), ∃ δ ∈ Ioc (0:ℝ) (min 1 (eps1 u)),
    ∃ (K : ℝ → ℝ → ℝ) (Ω r φ : ℝ → ℝ × ℝ → ℝ),
    let X := fun ε => K ε (invFunOn (bnTildeV n u V₀ Ωb rb ε) (Icc 0 V₀) S)
    let R := rb (u,S/2)
    let d := fun ε => coneDatum u u (X ε) (r ε) (φ ε)
    (∀ ε ∈ Ioo 0 δ,
      u < uEps ε ∧ uEps ε < K ε 0 ∧ K ε 0 < X ε ∧
      IsDoubleNullSolution 3 Λ (kM u (uEps ε) (X ε)) (Ω ε) (r ε) (φ ε) ∧
      r ε (u,u) = 0 ∧ ∀ v ∈ Icc u (X ε), 0 < partialV (kM u (uEps ε) (X ε)) (r ε) (u,v)) ∧
    (∀ ε ∈ Ioo 0 δ, |r ε (u,K ε 0) - rb (u,0)| ≤ Cd*ε*|u|^(q+2-2*η)) ∧
    (A ≤ CE → ∀ ε ∈ Ioo 0 δ, |r ε (u,X ε) - rb (u,S)| ≤ Cd*ε*|u|^(q+2-2*η)) ∧
    (∀ ε ∈ Ioo 0 δ,
      IsIncrDiffeoOn 4 (fun v => r ε (u,v)) (invFunOn (fun v => r ε (u,v)) (Icc u (X ε)))
        (Icc u (X ε)) (Icc 0 (r ε (u,X ε))) ∧ ContDiffOn ℝ 3 (d ε) (Icc 0 (r ε (u,X ε)))) ∧
    ((∀ ε ∈ Ioo 0 δ, |r ε (u,X ε) - rb (u,S)| ≤ Cd*ε*|u|^(q+2-2*η)) →
      ∃ ζ > (0:ℝ), ∀ lam ∈ Ioo (-ζ) 0, ∃ ΩT rT ψT : ℝ × ℝ → ℝ,
        IsDevelopment 3 Λ R (d (-lam)) (domainOfDependence R) ΩT rT ψT) := by
  obtain ⟨η,hη,A,hA,H⟩ := COV_NEGFAM_physical_family h₆ Λ hΛ n hn
  obtain ⟨UB,hUB,hRestrict⟩ := NegativeCut.admissible_cone n hn Λ hΛ
  refine ⟨η,hη,A,hA,?_⟩
  intro κ CE CI
  obtain ⟨U,hU,W,hW,hFamily⟩ := H κ CE CI
  refine ⟨min U UB,⟨lt_min hU.1 hUB.1,(min_le_left _ _).trans_lt hU.2⟩,W,hW,?_⟩
  intro a ha V₀ hV Ωb rb φb hBg q S u hu
  have haU : a ∈ Ico (-U) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans ha.1,ha.2⟩
  have haB : a ∈ Ico (-UB) 0 := ⟨(neg_le_neg (min_le_right _ _)).trans ha.1,ha.2⟩
  obtain ⟨hκ,hB⟩ := hRestrict haB hu hV.1 hBg
  subst κ
  obtain ⟨Cd,hCd,δ,hδ,K,Ω,r,φ,h⟩ := hFamily a haU V₀ hV Ωb rb φb hBg u hu
  refine ⟨Cd,hCd,δ,hδ,K,Ω,r,φ,?_⟩
  intro X R d
  have ha1 : -1 < a := (neg_lt_neg hU.2).trans_le haU.1
  obtain ⟨hS,_,_,_⟩ := NegativeCut.cut_chart ha1 hV.1 hu hBg
    (ε := δ/2) ⟨half_pos hδ.1,(half_le_self hδ.1.le).trans hδ.2⟩
  have hS' : (0:ℝ) < S := hS
  have hEnd : S ≤ V₀ := min_le_right _ _
  refine ⟨fun ε he => (h ε he).1,fun ε he => (h ε he).2.1,
    fun hAC ε he => (h ε he).2.2.2.1 hAC S ⟨hS'.le,le_rfl⟩,?_,?_⟩
  · intro ε he
    obtain ⟨hut,hStart,hEndX,hSol,hZero,hSlope⟩ := (h ε he).1
    exact COV_NEGFAM_radial_datum hut (hStart.trans hEndX) hSol hZero hSlope
  intro hError
  let I := Icc (b0VGamma n u) V₀
  have hGauge := b0GaugeFf_fromSolution_of_inputs hn hΛ hu.2 hB.1 hB.2.2.1 hV.1
  have hMono : StrictMonoOn (gaugeF u rb) I := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hGauge.1.continuousOn
    intro v hv
    rw [← derivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hv)]
    exact (hGauge.2.1 v (interior_subset hv)).2
  have hsI : S ∈ I := ⟨(b0Vchart_neg (n := n) hu.2).le.trans hS'.le,hEnd⟩
  have hfI : S/2 ∈ I := ⟨(b0Vchart_neg (n := n) hu.2).le.trans (half_pos hS').le,
    (half_le_self hS'.le).trans hEnd⟩
  have hg := hMono hfI hsI (half_lt_self hS')
  change 2 * R < 2 * rb (u,S) at hg
  let B := Cd * |u|^(q+2-2*η)
  have hBpos : 0 < B := mul_pos hCd (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _)
  let σ := min δ ((rb (u,S)-R)/B)
  have hσ : 0 < σ := lt_min hδ.1 (div_pos (by linarith only [hg]) hBpos)
  let κ := kappaLN n (b0c n) Λ
  let c := b0c n
  let hc := b0Par_c_sq_mem n hn
  let UF := R1fu287.r1fU_UF Λ hΛ c (hc.2 hc.1).1 (hc.2 hc.1).2
  let Cc := Cd*|u|^(-η)
  have hCc : 0 < Cc := mul_pos hCd (Real.rpow_pos_of_pos (abs_pos.mpr hu.2.ne) _)
  let e := familyThreshold (eps1 u) (κ*S*|u|^(2*η)/(16*Cd))
    (κ*(S/2)*|u|^η/(8*Cc)) σ 1 (1/Real.logb 2 (1/UF)) []
  have heσ : e ≤ σ := by
    dsimp only [e,familyThreshold,List.foldr_nil]
    exact (min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have heδ (ε : ℝ) (he : ε ∈ Ioo 0 e) : ε ∈ Ioo 0 δ :=
    ⟨he.1,he.2.trans_le (heσ.trans (min_le_left _ _))⟩
  have hReach (ε : ℝ) (he : ε ∈ Ioo 0 e) : R < r ε (u,X ε) := by
    have hSmall := (lt_div_iff₀ hBpos).mp (he.2.trans_le (heσ.trans (min_le_right _ _)))
    have hE := (abs_le.mp (hError ε (heδ ε he))).1
    change ε * (Cd * |u|^(q+2-2*η)) < rb (u,S)-R at hSmall
    linarith only [hE,hSmall]
  have hCE := NegativeCut.exterior_constant ha.2 hV.1 hBg
  have huU : u ∈ Ico (-U) 0 := ⟨haU.1.trans hu.1.le,hu.2⟩
  obtain ⟨ζ,hζ,_,R',_,hR',hMax⟩ := hBN n hn Λ hΛ η hη CE hCE CI Cd Cc 1
    hBg.2.2.2.2.2.1 hCd hCc one_pos U hU V₀ hV.1 V₀ ⟨hV.1,le_rfl⟩ u huU
    Ωb rb φb hB σ hσ [] (by simp) K Ω r φ (fun ε he => (h ε (heδ ε he)).2.2.2.2) hReach
  change R' = R at hR'
  subst R'
  refine ⟨ζ,hζ,?_⟩
  intro lam hlam
  obtain ⟨⟨D,ΩT,rT,ψT,hM⟩,hAll⟩ := hMax lam hlam
  have hD := hAll D ΩT rT ψT hM
  refine ⟨ΩT,rT,ψT,?_⟩
  have hDatum : negativeFamily (fun ε ξ => φ ε (u,ξ))
      (fun ε => invFunOn (fun ξ => r ε (u,ξ)) (Icc u (X ε)))
      (initialScalar n u V₀ rb φb) lam = d (-lam) := by
    funext ρ
    exact ite_eq_left hlam.2
  rw [← hDatum,← hD]
  exact hM.1

end CriticalCollapse.Cond
