module

public import CriticalCollapse.Proofs.Ri211.GammaFlux
public import CriticalCollapse.Proofs.Ri211.GammaRemainder
public import CriticalCollapse.Proofs.LocRi191.A3Root

@[expose] public section
namespace CriticalCollapse.Ri211
open Set MeasureTheory DoubleNull CentreExt GarfExact LocRi191

/-- Graph node P:main-proposition-region-i#improve-A2-gamma (arXiv v1 L.1134–1141): the full pointwise and integrated estimates and the factor-one-half
A2 improvement. The source A1–A3 assumptions hold on the bootstrap triangle.
C and U depend only on c and |Lambda|, and precede delta1, the initial time,
the triangle and the solution. No centre-initialization edge is used. -/
theorem mainPropositionRegionI_improveA2_gamma (c Λ : ℝ) (hΛ : Λ < 0)
    (hc : 3/4 ≤ c^2) (hc1 : c^2 < 1) :
    ∃ C > 0, ∃ U > 0, ∀ δ₁ : ℝ, 0 ≤ δ₁ → ∀ uIn ∈ Ico (-U) 0, ∀ lo hi : ℝ,
    uIn ≤ lo → lo < hi → hi < 0 →
    let G := RiBoot.bootstrapTriangle (regionI c Λ uIn) lo hi
    ∀ Ω r φ : ℝ × ℝ → ℝ,
    IsDoubleNullSolution 2 Λ G Ω r φ → HasCenterData G (phiCenterLog c) Ω r φ →
    (∀ p ∈ G,
      (∫ t in p.1..p.2, (partialV G φ (p.1,t)-partialV D0 (phi c) (p.1,t))^2)+
      (∫ s in p.1..p.2, (partialU G φ (s,p.2)-partialU D0 (phi c) (s,p.2))^2) ≤
        r p*|p.1|^δ₁) →
    (∀ p ∈ G, |Real.log (Ω p/partialV G r p)-Real.log (garfinkleGamma c p)| ≤
      |p.1|^((2-alphaC c)/2)) →
    (∀ p ∈ G, |partialV G r p-1/2| ≤ |p.1|^((2-alphaC c)/2)) →
    ∀ p ∈ G,
      |partialV G (fun q => Real.log (Model2.renormLapse G Ω r q)-Real.log (gamma c q)) p| ≤
        C*(radius p*(partialV D0 (phi c) p)^2*|partialV G r p-1/2|+
          (partialV D0 (phi c) p)^2*|r p-radius p|+
          |p.1| *|partialV G φ p-partialV D0 (phi c) p|^2+
          |p.1| *|partialV D0 (phi c) p| *|partialV G φ p-partialV D0 (phi c) p|) ∧
      |Real.log (Model2.renormLapse G Ω r p)-Real.log (gamma c p)| ≤
        C*(|p.1|^(2-alphaC c)+|p.1|^(2+δ₁)+Real.sqrt (|Real.log (|p.1|)|) *|p.1|) ∧
      |Real.log (Model2.renormLapse G Ω r p)-Real.log (gamma c p)| ≤
        (1/2)*|p.1|^((2-alphaC c)/2) := by
  let d := c^2
  let β := (2-alphaC c)/2
  let K := (4:ℝ)^zC c*|Λ|^(1/c^2)
  have hd : 0 < d := by dsimp [d]; linarith only [hc]
  have hβ : 0 < β := by
    have hh := mul_pos (show 0 < 1-c^2 by linarith) (show 0 < c^2+2 by positivity)
    dsimp [β,alphaC]
    nlinarith only [hh]
  have hα : 0 < alphaC c := by unfold alphaC; positivity
  have hβ1 : β < 1 := by dsimp [β]; linarith only [hα]
  have hK : 0 < K := mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (abs_pos.mpr hΛ.ne) _)
  obtain ⟨CR,hCR,UR,hUR,hRadius⟩ := mainPropositionRegionI_improveA3_dvr c Λ hΛ hd hc1
  obtain ⟨UP,hUP,hPreliminary⟩ := LocexRi184.mainPropositionRegionI_preliminaryEstimates_constantFour β β hβ hβ
  let A := (80*CR/d)*(16*K^(-d))
  let L := |Real.log K|+2
  let C := 32*(A+4+2*Real.sqrt L+1)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hC : 0 < C := by dsimp [C]; nlinarith only [hA,Real.sqrt_nonneg L]
  have h32 : 32 ≤ C := by dsimp [C]; nlinarith only [hA,Real.sqrt_nonneg L]
  have hCA : 32*A ≤ C := by dsimp [C]; nlinarith only [hA,Real.sqrt_nonneg L]
  have hC4 : 32*4 ≤ C := by dsimp [C]; nlinarith only [hA,Real.sqrt_nonneg L]
  have hCL : 32*(2*Real.sqrt L) ≤ C := by dsimp [C]; nlinarith only [hA,Real.sqrt_nonneg L]
  obtain ⟨UC,hUC,hCutoff⟩ := improveA2_cutoff C β hC.le hβ hβ1
  let U := min UR (min UP (min UC (min 1 (Real.exp (-1)))))
  have hU : 0 < U := lt_min hUR (lt_min hUP (lt_min hUC (lt_min (by norm_num) (Real.exp_pos _))))
  refine ⟨C,hC,U,hU,?_⟩
  intro δ₁ hδ₁ uIn huIn lo hi huLo hlo hhi G Ω r φ hs hdata hA1 hA2 hA3
  have huR : uIn ∈ Ico (-UR) 0 := ⟨by
    have hh : U ≤ UR := min_le_left _ _
    linarith only [huIn.1,hh],huIn.2⟩
  have huP : uIn ∈ Ico (-UP) 0 := ⟨by
    have hh : U ≤ UP := (min_le_right _ _).trans (min_le_left _ _)
    linarith only [huIn.1,hh],huIn.2⟩
  have hD0 : G ⊆ D0 := fun p hp => ⟨hp.1.2.2.1,hp.2.2.2.2.trans_lt hhi⟩
  have hPre := hPreliminary uIn huP c Λ lo hi hhi G Ω r φ hs hdata Subset.rfl hA2 hA3
  have hγ : ∀ p ∈ G, |Ω p/partialV G r p| ≤ 4*|garfinkleGamma c p| :=
    fun p hp => (hPre p hp).2.2.1
  have hrad : ∀ p ∈ G, r p ≤ 4*(|p.1|-|p.2|) := fun p hp => (hPre p hp).2.2.2.2.2
  have hR := hRadius uIn huR lo hi huLo hlo hhi Ω r φ hs hdata hγ hrad hA3
  have hpv : ∀ p ∈ G, 1/4 ≤ partialV G r p := by
    intro p hp
    have hQ := improveA3_bootstrap_triangle hd hΛ.ne hp
    have hh := improveA3_partialV_lower hs hΛ.le hp.1.2.2.1
      (fun t ht => hQ ⟨ht.1,ht.2,le_rfl⟩)
      (fun t ht => (hdata.1 (t,p.2) (hQ ⟨ht.1,ht.2,le_rfl⟩)).1)
      (hdata.2 (p.2,p.2) (hQ ⟨hp.1.2.2.1,le_rfl,le_rfl⟩) rfl).1
    linarith only [hh]
  have hAbs : |c| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith only [hc1,sq_nonneg (c+1),sq_nonneg (c-1)]
  intro p hp
  have hu : p.1 < 0 := hp.1.2.1
  have hv : p.2 < 0 := (hD0 hp).2
  have hUabs : |p.1| ≤ U := by
    rw [abs_of_neg hu]
    linarith only [huIn.1,hp.1.1]
  have hUone : |p.1| ≤ 1 := hUabs.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hUsmall : |p.1| ≤ Real.exp (-1) := hUabs.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hru : ∀ q ∈ G, r q ≤ 4*|q.1| := fun q hq =>
    (hrad q hq).trans (by nlinarith only [abs_nonneg q.2])
  have hder := improveA2_derivative_bound (c := c) hs hD0 hpv hp (hdata.1 p hp).1 (hru p hp)
  have hsum : 0 ≤ radius p*(partialV D0 (phi c) p)^2*|partialV G r p-1/2|+
      (partialV D0 (phi c) p)^2*|r p-radius p|+
      |p.1| *|partialV G φ p-partialV D0 (phi c) p|^2+
      |p.1| *|partialV D0 (phi c) p| *|partialV G φ p-partialV D0 (phi c) p| := by
    have hh := (garfExact_radius_sign (hD0 hp)).1
    positivity
  refine ⟨hder.trans (mul_le_mul_of_nonneg_right h32 hsum),?_⟩
  have hQ := improveA3_bootstrap_triangle hd hΛ.ne hp
  have hseg : ∀ t ∈ Icc p.1 p.2, (p.1,t) ∈ G := fun t ht => hQ ⟨le_rfl,ht.1,ht.2⟩
  have hflux := improveA2_flux hp.1.2.2.1 hv hd hCR.le hAbs hs hdata hD0 hpv hseg
    (fun t ht => hru _ (hseg t ht))
    (fun t ht => (hR (p.1,t) (hseg t ht)).2.2.1)
    (fun t ht => by
      have hh := (hR (p.1,t) (hseg t ht)).2.2.2.2.2.2
      have hm := mul_le_mul_of_nonneg_left (min_le_left
        (r (p.1,t)^3*(|p.1|/|t|)^d) (r (p.1,t)^2*|p.1|)) hCR.le
      exact hh.trans (by convert hm using 1; ring))
  let E := ∫ t in p.1..p.2, (partialV G φ (p.1,t)-partialV D0 (phi c) (p.1,t))^2
  have hE : E ≤ 4*|p.1| *|p.1|^δ₁ := by
    have hn : 0 ≤ ∫ s in p.1..p.2, (partialU G φ (s,p.2)-partialU D0 (phi c) (s,p.2))^2 :=
      intervalIntegral.integral_nonneg hp.1.2.2.1 (fun _ _ => sq_nonneg _)
    have hh := hA1 p hp
    have hm := mul_le_mul_of_nonneg_right (hru p hp) (Real.rpow_nonneg (abs_nonneg p.1) δ₁)
    dsimp only [E]
    linarith only [hn,hh,hm]
  have hVU : |p.2| ≤ |p.1| := by rw [abs_of_neg hu,abs_of_neg hv]; linarith only [hp.1.2.2.1]
  have hrem := improveA2_flux_remainder (abs_pos.mpr hu.ne) (abs_pos.mpr hv.ne) hVU hUone hδ₁ hE
  have hgeom := improveA3_region_weight c Λ hd hΛ.ne hp.1 (abs_nonneg p.1) (by nlinarith only [abs_nonneg p.1])
  have hbound : K*|p.1|^(d+2) ≤ |p.2| := by
    have he : 1+alphaC c/c^2 = d+2 := by
      rw [alphaC,mul_div_cancel_left₀ _ hd.ne']
      dsimp [d]
      ring
    have hh := hp.1.2.2.2
    rw [he] at hh
    rw [abs_of_neg hv]
    linarith only [hh]
  have hlog := improveA2_log_ratio hK (abs_pos.mpr hu.ne) (abs_pos.mpr hv.ne) hc1.le hUsmall hbound
  have hsqrt : Real.sqrt (Real.log (|p.1|/|p.2|)) ≤ Real.sqrt L*Real.sqrt (|Real.log (|p.1|)|) := by
    have hh := Real.sqrt_le_sqrt hlog
    rw [Real.sqrt_mul hL] at hh
    exact hh
  have hlogBound : |Real.log (Model2.renormLapse G Ω r p)-Real.log (gamma c p)| ≤
      C*(|p.1|^(2-alphaC c)+|p.1|^(2+δ₁)+Real.sqrt (|Real.log (|p.1|)|) *|p.1|) := by
    have hg := mul_le_mul_of_nonneg_left hgeom (show 0 ≤ 80*CR/d by positivity)
    have hs' := mul_le_mul_of_nonneg_left hsqrt (show 0 ≤ 2*|p.1| by positivity)
    have h1 := mul_le_mul_of_nonneg_right hCA (Real.rpow_nonneg (abs_nonneg p.1) (2-alphaC c))
    have h2 := mul_le_mul_of_nonneg_right hC4 (Real.rpow_nonneg (abs_nonneg p.1) (2+δ₁))
    have h3 := mul_le_mul_of_nonneg_right hCL (show 0 ≤ Real.sqrt (|Real.log (|p.1|)|) *|p.1| by positivity)
    dsimp only [A,d,K] at hg h1
    dsimp only [E] at hrem hflux
    nlinarith only [hflux,hrem.1,hrem.2,hg,hs',h1,h2,h3]
  refine ⟨hlogBound,?_⟩
  have hcut := hCutoff |p.1| ⟨abs_pos.mpr hu.ne,hUabs.trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))⟩ δ₁ hδ₁
  have heβ : 2*β = 2-alphaC c := by dsimp [β]; ring
  rw [heβ] at hcut
  exact hlogBound.trans hcut

end CriticalCollapse.Ri211
