module

public import CriticalCollapse.Proofs.RrChainB.RadiusVariation
public import CriticalCollapse.Proofs.Rij276.WaveDifference
public import CriticalCollapse.Proofs.Ria279.ClippedMonotonicitySeven

@[expose] public section
namespace CriticalCollapse.RrChainA
open Set MeasureTheory DoubleNull GarfExact Ria279 Rij276

/-- K4c: the physical mixed scalar jet is controlled by the improved
forcing and first jets through the within-domain wave equation. -/
theorem r63b4_improvedScalarMixed {D : Set (ℝ × ℝ)} {Λ c K B : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 2 Λ D Ω r φ)
    (hD0 : D ⊆ D0) {p : ℝ × ℝ} (hp : p ∈ D) (hlt : p.1 < p.2)
    (hr : 0 < r p)
    (hU : |partialU D r p| ≤ 3/4) (hV : |partialV D r p| ≤ 3/4) :
    let f := fun q => φ q-phi c q
    let Z := |p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)
    |scalarForcing D r c p| ≤ K*(r p)^2*Z →
    |partialU D f p| ≤ B*(r p)^2*Z → |partialV D f p| ≤ B*(r p)^2*Z →
    |partialU D (partialV D f) p| ≤ (K/2+3*B/4)*r p*Z := by
  intro f Z hF hfU hfV
  have hWave := rr63aC1_differenceWave (c := c) hs hD0 hp hlt
  change 2*r p*partialU D (partialV D f) p +
    partialU D r p*partialV D f p + partialV D r p*partialU D f p =
      scalarForcing D r c p at hWave
  have hm : 2*r p*partialU D (partialV D f) p =
      scalarForcing D r c p-partialU D r p*partialV D f p-partialV D r p*partialU D f p := by
    linarith only [hWave]
  have hh := (abs_sub (scalarForcing D r c p-partialU D r p*partialV D f p)
    (partialV D r p*partialU D f p)).trans (add_le_add
      (abs_sub (scalarForcing D r c p) (partialU D r p*partialV D f p)) le_rfl)
  rw [← hm,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*r p),abs_mul,abs_mul] at hh
  have h1 := mul_le_mul hU hfV (abs_nonneg _) (by norm_num)
  have h2 := mul_le_mul hV hfU (abs_nonneg _) (by norm_num)
  apply (mul_le_mul_iff_right₀ (show 0 < 2*r p by positivity)).1
  nlinarith only [hh,h1,h2,hF]

/-- K4b: integrating the first and mixed physical scalar jets with
their negative power in the outgoing coordinate gives the second
value and incoming-derivative forms, including the factor |v|. -/
theorem r63b4_refineScalarAlongOutgoing {D : Set (ℝ × ℝ)} {f r : ℝ × ℝ → ℝ}
    {u v d K M : ℝ} (huv : u ≤ v) (hv : v < 0) (hd : 3/4 ≤ d)
    (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hD : UniqueDiffOn ℝ D) (hf : ContDiffOn ℝ 3 f D)
    (hseg : ∀ t ∈ Icc u v, (u,t) ∈ D)
    (hcl : ∀ t ∈ Icc u v, (u,t) ∈ closure (interior D))
    (hz : f (u,u) = 0 ∧ partialU D f (u,u) = 0)
    (hr : ∀ t ∈ Icc u v, 0 ≤ r (u,t) ∧ r (u,t) ≤ r (u,v))
    (hfirst : ∀ t ∈ Icc u v,
      |partialV D f (u,t)| ≤ K*(r (u,t))^2*(|u|^(d-1/2)*|t|^(-d-1/2)))
    (hmixed : ∀ t ∈ Icc u v,
      |partialU D (partialV D f) (u,t)| ≤ M*r (u,t)*(|u|^(d-1/2)*|t|^(-d-1/2))) :
    let Z := |u|^(d-1/2)*|v|^(-d-1/2)
    |f (u,v)| ≤ 4*K*(r (u,v))^2*Z*|v| ∧
    |partialU D f (u,v)| ≤ 4*M*r (u,v)*Z*|v| := by
  intro Z
  let a := d-1/2
  have ha : 0 < a := by dsimp [a]; linarith only [hd]
  have hae : -a-1 = -d-1/2 := by dsimp [a]; ring
  have hr₀ := (hr v ⟨huv,le_rfl⟩).1
  have hfa := RrChainB.rr63Dc2I2_secondC0 hD (hf.of_le (by norm_num)) huv hv ha hr₀ hK
    hseg hz.1 hr (fun t ht => by rw [hae, mul_assoc (K*(r (u,t))^2)]; exact hfirst t ht)
  let R := fun q => Real.sqrt (r q)
  have hUp : ContDiffOn ℝ 2 (partialU D f) D := contDiffOn_partialU (n := 2) hf hD
  have hU := RrChainB.rr63Dc2I2_secondC0 hD hUp huv hv ha (Real.sqrt_nonneg (r (u,v))) hM
    hseg hz.2 (r := R) (fun t ht => ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt (hr t ht).2⟩)
    (fun t ht => by
      rw [hae,show R (u,t)^2 = r (u,t) from Real.sq_sqrt (hr t ht).1,
        ← partialU_partialV_comm (hf.of_le (by norm_num)) hD (hseg t ht) (hcl t ht),
        mul_assoc (M*r (u,t))]
      exact hmixed t ht)
  have hcoef (x : ℝ) (hx : 0 ≤ x) : x/a ≤ 4*x :=
    (div_le_iff₀ ha).2 (by
      have hh := mul_nonneg hx (show 0 ≤ 4*a-1 by dsimp [a]; linarith only [hd])
      nlinarith only [hh])
  rw [hae] at hfa hU
  rw [show R (u,v)^2 = r (u,v) from Real.sq_sqrt hr₀] at hU
  change |f (u,v)| ≤ (K/a)*(r (u,v))^2*Z*|v| at hfa
  change |partialU D f (u,v)| ≤ (M/a)*r (u,v)*Z*|v| at hU
  have hK' := hcoef K hK
  have hM' := hcoef M hM
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  exact ⟨hfa.trans (by gcongr),hU.trans (by gcongr)⟩

/-- K4b–K4c analytic assembly: the mixed wave estimate and the
negative-power integration give both minimum weights on a closed
domain preserved by the outgoing segments. -/
theorem r63b4_refineScalarOnRegion {D : Set (ℝ × ℝ)} {Λ c K B A : ℝ}
    {Ω r φ : ℝ × ℝ → ℝ} (hs : IsDoubleNullSolution 3 Λ D Ω r φ)
    (hD0 : D ⊆ D0) (hcl : D ⊆ closure (interior D))
    (hdata : HasCenterData D (phiCenterLog c) Ω r φ)
    (hc : 3/4 ≤ c^2) (hK : 0 ≤ K) (hB : 0 ≤ B) (hA : 0 ≤ A)
    (hseg : ∀ p ∈ D, ∀ t ∈ Icc p.1 p.2, (p.1,t) ∈ D)
    (hrU : ∀ p ∈ D, |partialU D r p| ≤ 3/4)
    (hrV : ∀ p ∈ D, partialV D r p ∈ Icc 0 (3/4)) :
    let f := fun q => φ q-phi c q
    let Z := fun p : ℝ × ℝ => |p.1|^(c^2-1/2)*|p.2|^(-c^2-1/2)
    (∀ u, (u,u) ∈ D → partialU D f (u,u) = 0 ∧
      partialU D (partialV D f) (u,u) = 0) →
    (∀ p ∈ D, |scalarForcing D r c p| ≤ K*(r p)^2*Z p ∧
      |f p| ≤ A*(r p)^3*Z p ∧
      |partialU D f p| ≤ B*(r p)^2*Z p ∧ |partialV D f p| ≤ B*(r p)^2*Z p) →
    let C := A+4*B+4*(K/2+3*B/4)
    ∀ p ∈ D,
      |f p| ≤ C*min ((r p)^3*Z p) ((r p)^2*Z p*|p.2|) ∧
      |partialU D f p| ≤ C*min ((r p)^2*Z p) (r p*Z p*|p.2|) ∧
      |partialV D f p| ≤ B*(r p)^2*Z p ∧
      |partialU D (partialV D f) p| ≤ (K/2+3*B/4)*r p*Z p := by
  intro f Z hjet hpre C
  let M := K/2+3*B/4
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hf : ContDiffOn ℝ 3 f D := hs.2.2.2.2.1.sub
    (((garfExact_smooth c).2.of_le (by norm_num) : ContDiffOn ℝ 3 (phi c) D0).mono hD0)
  have hZ (q : ℝ × ℝ) : 0 ≤ Z q := by dsimp [Z]; positivity
  have hMix (p : ℝ × ℝ) (hp : p ∈ D) :
      |partialU D (partialV D f) p| ≤ M*r p*Z p := by
    rcases (hD0 hp).1.lt_or_eq with hlt | heq
    · have hR := hdata.1 p hp
      have hr : 0 < r p := lt_of_le_of_ne hR.1 (fun h => hlt.ne (hR.2.mp h.symm))
      have hv := hrV p hp
      have hv' : |partialV D r p| ≤ 3/4 := by rw [abs_of_nonneg hv.1]; exact hv.2
      obtain ⟨hF,_,hu,hv⟩ := hpre p hp
      exact r63b4_improvedScalarMixed (LocRi191.gtContU_solution_two hs) hD0 hp hlt hr
        (hrU p hp) hv' hF hu hv
    · have hpp : p = (p.1,p.1) := Prod.ext rfl heq.symm
      have hz := (hjet p.1 (hpp ▸ hp)).2
      have hn : 0 ≤ r p := (hdata.1 p hp).1
      have hzero : partialU D (partialV D f) p = 0 := by rw [hpp]; exact hz
      rw [hzero,abs_zero]
      positivity
  intro p hp
  let u := p.1
  let v := p.2
  have hUV := (hD0 hp).1
  have hseg' (t : ℝ) (ht : t ∈ Icc u v) := hseg p hp t ht
  have hcc : (u,u) ∈ D := hseg' u ⟨le_rfl,hUV⟩
  have hf0 : f (u,u) = 0 := by
    change φ (u,u)-phi c (u,u) = 0
    rw [(hdata.2 _ hcc rfl).2.1,(garfExact_centre c u (hD0 hcc).2).2.2.2.1]
    simp only [phiCenterLog,sub_self]
  have hr (t : ℝ) (ht : t ∈ Icc u v) : 0 ≤ r (u,t) ∧ r (u,t) ≤ r (u,v) := by
    have hS : MapsTo (fun s => (u,s)) (Icc t v) D := fun s hs => hseg' s ⟨ht.1.trans hs.1,hs.2⟩
    have hi := Gt18p.integral_partialV ht.2 hs.2.1 (hs.2.2.2.1.of_le (by norm_num)) hS
    have hnon : 0 ≤ ∫ s in t..v, partialV D r (u,s) :=
      intervalIntegral.integral_nonneg ht.2 (fun s hs => (hrV _ (hS hs)).1)
    rw [hi] at hnon
    exact ⟨(hdata.1 _ (hseg' t ht)).1,sub_nonneg.mp hnon⟩
  obtain ⟨hval,hu⟩ := r63b4_refineScalarAlongOutgoing hUV (hD0 hp).2 hc hB hM
    hs.2.1 hf hseg' (fun t ht => hcl (hseg' t ht)) ⟨hf0,(hjet u hcc).1⟩ hr
    (fun t ht => (hpre _ (hseg' t ht)).2.2.2) (fun t ht => hMix _ (hseg' t ht))
  change |f p| ≤ 4*B*(r p)^2*Z p*|p.2| at hval
  change |partialU D f p| ≤ 4*M*r p*Z p*|p.2| at hu
  have hpR : 0 ≤ r p := (hdata.1 p hp).1
  have hh := hZ p
  have hCA : A ≤ C := by change A ≤ A+4*B+4*M; linarith only [hB,hM]
  have hCB : B ≤ C := by change B ≤ A+4*B+4*M; linarith only [hA,hB,hM]
  have hC4 : 4*B ≤ C := by change 4*B ≤ A+4*B+4*M; linarith only [hA,hM]
  have hCM : 4*M ≤ C := by change 4*M ≤ A+4*B+4*M; linarith only [hA,hB]
  have hC : 0 ≤ C := hA.trans hCA
  simp only [mul_min_of_nonneg _ _ hC]
  obtain ⟨_,h0,h1,h2⟩ := hpre p hp
  have g0 := mul_le_mul_of_nonneg_right hCA (show 0 ≤ (r p)^3*Z p by positivity)
  have g1 := mul_le_mul_of_nonneg_right hC4 (show 0 ≤ (r p)^2*Z p*|p.2| by positivity)
  have g2 := mul_le_mul_of_nonneg_right hCB (show 0 ≤ (r p)^2*Z p by positivity)
  have g3 := mul_le_mul_of_nonneg_right hCM (show 0 ≤ r p*Z p*|p.2| by positivity)
  exact ⟨le_min (h0.trans (by simpa only [mul_assoc] using g0))
      (hval.trans (by simpa only [mul_assoc] using g1)),
    le_min (h1.trans (by simpa only [mul_assoc] using g2))
      (hu.trans (by simpa only [mul_assoc] using g3)),h2,hMix p hp⟩

end CriticalCollapse.RrChainA
