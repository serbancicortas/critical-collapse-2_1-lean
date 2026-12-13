module

public import CriticalCollapse.Proofs.LocRi191.A3
public import CriticalCollapse.Proofs.LocRi191.RegionPast

@[expose] public section
namespace CriticalCollapse.LocRi191
open Set MeasureTheory DoubleNull CentreExt

/-- Graph node P:main-proposition-region-i#improve-A3-dvr (arXiv v1 L.1122–1132),
full bootstrap-domain export. The preliminary gamma/radius comparisons are
exactly the landed predecessor's conclusions. The source A3 hypothesis has
delta3=(2-alphaC c)/2. C and U depend only on c and |Lambda| and are selected
before uIn, the bootstrap domain, and every field. All derivatives are within
that source bootstrap domain, including its centre and characteristic edges. -/
theorem mainPropositionRegionI_improveA3_dvr (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 0 < c^2) (hc1 : c^2 < 1) :
    ∃ C > 0, ∃ U > 0, ∀ uIn ∈ Ico (-U) 0, ∀ lo hi : ℝ,
    uIn ≤ lo → lo < hi → hi < 0 →
    let G := RiBoot.bootstrapTriangle (regionI c Λ uIn) lo hi
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ G Ω r φ → HasCenterData G (phiCenterLog c) Ω r φ →
    (∀ p ∈ G, |Ω p/partialV G r p| ≤ 4*|garfinkleGamma c p|) →
    (∀ p ∈ G, r p ≤ 4*(|p.1|-|p.2|)) →
    (∀ p ∈ G, |partialV G r p-1/2| ≤ |p.1|^((2-alphaC c)/2)) →
    ∀ p ∈ G,
      |Real.log (partialV (G) r p)-Real.log (1/2)| ≤
        (|Λ|/2)*∫ t in p.1..p.2,
          |r (t,p.2)*(Ω (t,p.2)/partialV (G) r (t,p.2))| ∧
      |Real.log (partialV (G) r p)-Real.log (1/2)| ≤
        C*r p^2*(|p.1|/|p.2|)^(c^2) ∧
      |partialV (G) r p-1/2| ≤ C*r p^2*(|p.1|/|p.2|)^(c^2) ∧
      |partialV (G) r p-1/2| ≤ C*|p.1|^(2-alphaC c) ∧
      |partialV (G) r p-1/2| ≤ (1/2)*|p.1|^((2-alphaC c)/2) ∧
      |partialU (G) r p+1/2| ≤
        C*min (r p^2*(|p.1|/|p.2|)^(c^2)) (r p*|p.1|) ∧
      |r p-garfinkleR p| ≤
        C*min (r p^3*(|p.1|/|p.2|)^(c^2)) (r p^2*|p.1|) := by
  obtain ⟨C,hC,U₀,hU₀,hbound⟩ := mainPropositionRegionI_improveA3 c Λ hΛ hc hc1
  let K := (4:ℝ)^zC c*|Λ|^(1/c^2)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨U₁,hU₁,hsmall⟩ := improveA3_small_rpow K (c^2+1) hK (by positivity)
  let U := min U₀ U₁
  refine ⟨C,hC,U,lt_min hU₀ hU₁,?_⟩
  intro uIn huIn lo hi huLo hLoHi hhi G Ω r φ hs hdata hγ hrad hA3
  have hu₀ : uIn ∈ Ico (-U₀) 0 := ⟨by
    have hh : U ≤ U₀ := min_le_left _ _
    linarith only [huIn.1,hh],huIn.2⟩
  have huabs : |uIn| ≤ U₁ := by
    rw [abs_of_neg huIn.2]
    have hh : U ≤ U₁ := min_le_right _ _
    linarith only [huIn.1,hh]
  have hdiag := improveA3_bootstrap_centre hc huLo hhi (hsmall |uIn| ⟨abs_nonneg _,huabs⟩)
  have hRU : ∀ t ∈ Icc lo hi, partialU G r (t,t) = -(1/2) := by
    intro t ht
    have htd := hdiag t ht
    have hrd := hs.2.2.2.1.differentiableOn (by norm_num) (t,t) htd
    have hdg : UniqueDiffWithinAt ℝ {s : ℝ | ((s,s) : ℝ × ℝ) ∈ G} t :=
      (uniqueDiffOn_Icc hLoHi t ht).mono (fun s hs => hdiag s hs)
    have hh := Ode3.partialU_add_partialV_eq_zero_of_const_on_diagonal (c := 0) hrd
      (fun s hs => (hdata.1 (s,s) hs).2.mpr rfl) hdg (hs.2.1 _ htd) htd
    rw [(hdata.2 (t,t) htd rfl).1] at hh
    linarith only [hh]
  have hr : ∀ p ∈ G, 0 ≤ r p := fun p hp => (hdata.1 p hp).1
  have hRV : ∀ p ∈ G, 1/2 ≤ partialV G r p := by
    intro p hp
    have hQ := improveA3_bootstrap_triangle hc hΛ.ne hp
    exact improveA3_partialV_lower hs hΛ.le hp.1.2.2.1
      (fun t ht => hQ ⟨ht.1,ht.2,le_rfl⟩)
      (fun t ht => hr _ (hQ ⟨ht.1,ht.2,le_rfl⟩))
      (hdata.2 (p.2,p.2) (hQ ⟨hp.1.2.2.1,le_rfl,le_rfl⟩) rfl).1
  intro p hp
  have hQG := improveA3_bootstrap_triangle hc hΛ.ne hp
  have hlog := improveA3_log_integral_bound hs (fun q hq => by linarith only [hRV q hq])
    hp.1.2.2.1 (fun t ht => hQG ⟨ht.1,ht.2,le_rfl⟩)
    (hdata.2 (p.2,p.2) (hQG ⟨hp.1.2.2.1,le_rfl,le_rfl⟩) rfl).1
  refine ⟨hlog,?_⟩
  by_cases he : p.1 = p.2
  · rcases p with ⟨x,y⟩
    dsimp only at he
    subst y
    have hpD : (x,x) ∈ G := hp
    have hr0 : r (x,x) = 0 := (hdata.1 _ hpD).2.mpr rfl
    have hv0 := (hdata.2 (x,x) hpD rfl).1
    have hu0 := hRU x ⟨hp.2.1,hp.2.2.1⟩
    have hw0 : 0 ≤ C*|x|^(2-alphaC c) := mul_nonneg hC.le (Real.rpow_nonneg (abs_nonneg _) _)
    have hwβ : 0 ≤ |x|^((2-alphaC c)/2) := Real.rpow_nonneg (abs_nonneg _) _
    simp [hr0,hv0,hu0,garfinkleR,hw0,hwβ]
  · have hlt : p.1 < p.2 := lt_of_le_of_ne hp.1.2.2.1 he
    have hv : p.2 < 0 := hp.2.2.2.2.trans_lt hhi
    let Q := centreTriangle p.1 p.2
    have hQ : UniqueDiffOn ℝ Q := uniqueDiffOn_centreTriangle hlt
    have hsolQ := Model2.isDoubleNullSolution_mono hs hQG hQ
    have hdataQ := hasCenterData_restrict hs hdata hQG hQ
    have eV : ∀ q ∈ Q, partialV Q r q = partialV G r q := fun q hq =>
      Model2.partialV_subset hQG hQ hq
        (hs.2.2.2.1.differentiableOn (by norm_num) q (hQG hq))
    have eU : ∀ q ∈ Q, partialU Q r q = partialU G r q := fun q hq =>
      Model2.partialU_subset hQG hQ hq
        (hs.2.2.2.1.differentiableOn (by norm_num) q (hQG hq))
    have hh := hbound uIn hu₀ p.1 p.2 hlt hv
      (fun q hq => (hQG hq).1) Ω r φ hsolQ hdataQ
      (fun q hq => by rw [eV q hq]; exact hγ q (hQG hq))
      (fun q hq => hrad q (hQG hq))
      (fun q hq => by rw [eV q hq]; exact hA3 q (hQG hq))
      p ⟨le_rfl,hlt.le,le_rfl⟩
    have hpQ : p ∈ Q := ⟨le_rfl,hlt.le,le_rfl⟩
    have eVp : partialV (centreTriangle p.1 p.2) r p = partialV G r p := eV p hpQ
    have eUp : partialU (centreTriangle p.1 p.2) r p = partialU G r p := eU p hpQ
    simpa only [eVp,eUp] using hh.2

end CriticalCollapse.LocRi191
