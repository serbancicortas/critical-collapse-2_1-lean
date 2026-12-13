module

public import CriticalCollapse.Proofs.BpChainB.BarExact
public import CriticalCollapse.Proofs.BpChainB.LandedMatching
public import CriticalCollapse.Proofs.BpChainB.RectangleConstruction
public import CriticalCollapse.Proofs.BpChainB.LocalBootstrap

@[expose] public section
namespace CriticalCollapse.BpChainB
open Set Filter Topology Model2 Bpx292 Geom MeasureTheory

/-- Graph node BP-PERT-LOC, for every
source exponent p >= 2: a positive-height rectangle in the actual
transformed maximal development, all four local estimates and a common
shorter rectangle with A0/A1'/A2'/A3'. The sole open predecessor is the
complete BP-BS conclusion; the landed exact-representations node is
instantiated internally. Every geometric and analytic
construction, including the height choice, is proved internally. -/
theorem bpPertLoc_landed_of_inputs {p : ℕ} (hp : 2 ≤ p) {Λ R vStar lam : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {datum : ℝ → ℝ}
    {D0 D : Set (ℝ × ℝ)} {O0 r0 phi0 O r phi : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R datum D0 O0 r0 phi0)
    (hD0 : D0 = {p ∈ domainOfDependence R | p.1 < vStar})
    (hm : IsMaximalDevelopment 3 Λ R (BpChainC.General.phiLam p datum vStar lam) D O r phi)
    {uTop : ℝ} (huTop : uTop ∈ Ico (-vStar) 0) (hlam : lam ≠ 0) :
    let E := barD r0 vStar D0
    let F := barD r0 vStar (D ∩ {q | q.1 < vStar})
    let Ob := barO r0 vStar O0
    let Ol := barO r0 vStar O
    let rb := barPull r0 vStar r0
    let rl := barPull r0 vStar r
    let pb := barPull r0 vStar phi0
    let pl := barPull r0 vStar phi
    let g0 := renormLapse E Ob rb
    let gl := renormLapse F Ol rl
    let theta0 := renormDvPhi E rb pb
    let thetal := renormDvPhi F rl pl
    let bl := coneB (-Λ) (-vStar) F Ol rl
    let gamma := fun u => g0 (u,0)
    let b := fun u => coneB (-Λ) (-vStar) E Ob rb (u,0)
    let s := coneS (-Λ) (-vStar) E Ob rb
    ∀
    (hBPBs : (∀ q ∈ E, 1 ≤ hawkingMass (-(-Λ)) E Ob rb q ∧ hawkingMass (-(-Λ)) E Ob rb q ≤ 1 + (-Λ) * rb q ^ 2) ∧
      (∀ u ∈ Ico (-vStar) 0, 8 / ((-Λ) * u ^ 2) ≤ gamma u) ∧
      (∀ q ∈ E, partialV E rb q = (1 / 2 : ℝ) * Real.exp (-coneB (-Λ) (-vStar) E Ob rb q)) ∧
      AntitoneOn (fun u => Ob (u, 0)) (Ico (-vStar) 0) ∧
      (∀ u ∈ Ico (-vStar) 0, Real.exp (-b u) * gamma u = 2 * Ob (u, 0) ∧
        Real.exp (-b u) * gamma u ≤ 2 * Ob (-vStar,0)) ∧
      (∀ u ∈ Ico (-vStar) 0, 2 * Real.log ((-vStar) / u) ≤ b u ∧ Real.exp (-b u) ≤ (u / (-vStar)) ^ 2) ∧
      Tendsto b (𝓝[<] 0) atTop ∧
      (∀ u ∈ Ico (-vStar) 0, s u ≤ (|(-vStar)| / 4) * b u) ∧
      MonotoneOn s (Ico (-vStar) 0) ∧ MonotoneOn b (Ico (-vStar) 0) ∧
      (∀ u ∈ Ico (-vStar) 0, (∫ t in (-vStar)..u, |t| * gamma t * Real.exp (b t)) =
        (4 / (-Λ)) * (Real.exp (b u) - 1)))
,
    ∃ sigma ∈ Ioc 0 (2*R-vStar), ∃ C : ℝ, 0 < C ∧ ∃ omega : ℝ × ℝ → ℝ,
      Icc (-vStar) uTop ×ˢ Icc 0 sigma ⊆ F ∧
      (∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 sigma, 0 < partialV F rl q ∧ 0 < partialV E rb q) ∧
      (∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 sigma,
        |rl q-rb q|+|gl q-g0 q|+|partialU F rl q-partialU E rb q|+
          |Real.sqrt (rl q)*partialU F pl q-Real.sqrt (rb q)*partialU E pb q| ≤ C*|lam| *q.2^(p+1) ∧
        |thetal q-theta0 q|+|partialV F rl q-partialV E rb q| ≤ C*|lam| *q.2^p ∧
        |thetal q-theta0 q-Real.exp (bl q)*lam*q.2^p| ≤ C*|lam| *q.2^(p+1) ∧
        (∫ t in (0 : ℝ)..q.2, (thetal (q.1,t)-theta0 (q.1,t))^2) =
          lam^2*Real.exp (2*b q.1)*q.2^(2*p+1)*(1/((2*p+1 : ℕ) : ℝ)+omega q) ∧ |omega q| ≤ C*q.2) ∧
      ∃ delta ∈ Ioc 0 sigma, ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 delta,
        0 < partialV F rl q ∧ partialV F rl q ≤ Real.exp (-b q.1) ∧
        |gl q-gamma q.1| ≤ 2*Real.exp (-b q.1)*q.2^(1/4 : ℝ)*|q.1| *(gamma q.1)^2 ∧
        (∫ t in (0 : ℝ)..q.2, (thetal (q.1,t)-theta0 (q.1,t))^2) ≤
          10*lam^2*q.2^(2*p+1)*Real.exp (2*b q.1) := by
  dsimp only
  intro hBPBs
  let E := barD r0 vStar D0
  let F := barD r0 vStar (D ∩ {q | q.1 < vStar})
  let Ob := barO r0 vStar O0
  let Ol := barO r0 vStar O
  let rb := barPull r0 vStar r0
  let rl := barPull r0 vStar r
  let pb := barPull r0 vStar phi0
  let pl := barPull r0 vStar phi
  let gamma := fun u => renormLapse E Ob rb (u,0)
  let b := fun u => coneB (-Λ) (-vStar) E Ob rb (u,0)
  let DC := D ∩ {q : ℝ × ℝ | q.1 < vStar}
  have hdC := Prio17.development_before hvStar.1 hm.1
  have hDuC : ∀ q ∈ DC, q.1 < vStar := fun _ hq => hq.2
  have hu0 : ∀ p ∈ D0, p.1 < vStar := fun p hp => (hD0 ▸ hp).2
  have hcov := Prio17.bpGauge_covariance_development hΛ hvStar hD0 hm0 hdC hDuC
  have hcov0 := Prio17.bpGauge_covariance_development hΛ hvStar hD0 hm0 hm0.1 hu0
  have hl : IsDoubleNullSolution 2 (-(-Λ)) F Ol rl pl := by
    simpa only [neg_neg] using BpChainA.solution_two_of_three hcov.1
  have hb : IsDoubleNullSolution 2 (-(-Λ)) E Ob rb pb := by
    simpa only [neg_neg] using BpChainA.solution_two_of_three hcov0.1
  have hdata := landed_bar_cone_matching hp hΛ hvStar hm0 hD0 hm
  have hE : E = Ico (-vStar) 0 ×ˢ Icc 0 (2*R-vStar) :=
    background_bar_domain hΛ hvStar hm0.1 hD0
  have hrel := bar_domain_relatively_open hΛ hvStar hm0.1 hD0 hdC hDuC
  have hrv0 : ∀ q ∈ E, 0 < partialV E rb q := by
    intro q hq
    rw [hBPBs.2.2.1 q hq]
    positivity
  have hline : ∀ u ∈ Icc (-vStar) uTop, (u,(0 : ℝ)) ∈ F ∧ 0 < partialV F rl (u,0) := by
    intro u hu
    have hmatch := hdata.1 u ⟨hu.1,hu.2.trans_lt huTop.2⟩
    exact ⟨hmatch.1,by rw [hmatch.2.2.2.2.2]; exact hrv0 _ hmatch.2.1⟩
  have hdc := (DoubleNull.contDiffOn_partialV (n := 1)
    (hl.2.2.2.1.of_le (by norm_num)) hl.2.1).continuousOn
  obtain ⟨sigma0,hsigma0,hrect⟩ := strip_positive_function_rectangle huTop
    (by linarith only [hvStar.2]) hrel hdc hline
  let sigma := min sigma0 1
  have hsigma : sigma ∈ Ioc 0 (2*R-vStar) :=
    ⟨lt_min hsigma0.1 zero_lt_one,(min_le_left _ _).trans hsigma0.2⟩
  have hsub : Icc (-vStar) uTop ×ˢ Icc 0 sigma ⊆ Icc (-vStar) uTop ×ˢ Icc 0 sigma0 :=
    fun q hq => ⟨hq.1,hq.2.1,hq.2.2.trans (min_le_left _ _)⟩
  have hKF : Icc (-vStar) uTop ×ˢ Icc 0 sigma ⊆ F := fun q hq => (hrect q (hsub hq)).1
  have hKE : Icc (-vStar) uTop ×ˢ Icc 0 sigma ⊆ E := by
    intro q hq
    rw [hE]
    exact ⟨⟨hq.1.1,hq.1.2.trans_lt huTop.2⟩,hq.2.1,hq.2.2.trans hsigma.2⟩
  have hrvl : ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 sigma, 0 < partialV F rl q :=
    fun q hq => (hrect q (hsub hq)).2
  have hrvb := fun q hq => hrv0 q (hKE hq)
  obtain ⟨hf,hn⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hm0.1 hD0
  have hnorm0 : ∀ u ∈ Icc (-vStar) uTop, rb (u,0) = -u/2 := by
    intro u hu
    have hh := hn u ⟨hu.1,hu.2.trans_lt huTop.2⟩
    dsimp only [rb,barPull]; rw [zero_add]; linarith only [hh]
  have hnorml : ∀ u ∈ Icc (-vStar) uTop, rl (u,0) = -u/2 := by
    intro u hu
    exact ((hdata.1 u ⟨hu.1,hu.2.trans_lt huTop.2⟩).2.2.2.1).trans (hnorm0 u hu)
  have hrl := rectangle_radius_lower (by simpa only [neg_neg] using hl) huTop.2 hKF hnorml hrvl
  have hrb := rectangle_radius_lower (by simpa only [neg_neg] using hb) huTop.2 hKE hnorm0 hrvb
  have hrho : 0 < |uTop|/2 := by rw [abs_of_neg huTop.2]; linarith only [huTop.2]
  have hrep := Prio17.bpPertLoc_exactRepresentations_chart (p := p) hp
    hΛ hvStar hm0 hD0 lam hlam (by exact hm) uTop sigma huTop hsigma hKF hrvl hrvb
  have hExact := And.intro hrep.1 hrep.2.1
  obtain ⟨C,hC,omega,hEst⟩ := bpPertLoc_estimates_of_inputs (p := p) (neg_pos.mpr hΛ) hlam
    (min_le_right _ _) hl hb huTop.1 hsigma.1.le hrho hKF hKE hrvl hrvb hrl hrb hExact
  have hMatch := incoming_cone_matching hl hb
    (fun u hu => (hdata.1 u hu).1) (fun u hu => (hdata.1 u hu).2.1)
    (fun u hu => ⟨(hdata.1 u hu).2.2.1,(hdata.1 u hu).2.2.2.1,(hdata.1 u hu).2.2.2.2.1⟩)
    (fun u hu => (hdata.1 u hu).2.2.2.2.2)
  have hgc : ContinuousOn gamma (Icc (-vStar) uTop) :=
    (gamma_continuousOn hb hKE (fun q hq => (hrvb q hq).ne')).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun u hu => ⟨hu,le_rfl,hsigma.1.le⟩)
  have hbc : ContinuousOn b (Icc (-vStar) uTop) := by
    change ContinuousOn (fun u => ∫ t in (-vStar)..u, ((-Λ)/2)*rb (t,0)*renormLapse E Ob rb (t,0)) (Icc (-vStar) uTop)
    apply Ext.continuousOn_primitive_Icc huTop.1
    exact (((hb.2.2.2.1.continuousOn.mono hKE).comp
      (continuous_id.prodMk continuous_const).continuousOn (fun u hu => ⟨hu,le_rfl,hsigma.1.le⟩)).const_mul ((-Λ)/2)).mul hgc
  have hg : ∀ u ∈ Icc (-vStar) uTop, 0 < gamma u := fun u hu =>
    div_pos (hb.2.2.2.2.2.1 _ (hKE ⟨hu,le_rfl,hsigma.1.le⟩)) (hrvb _ ⟨hu,le_rfl,hsigma.1.le⟩)
  obtain ⟨G,hG,hLip⟩ := local_lapse_height_lipschitz hl hsigma.1.le hKF (fun q hq => (hrvl q hq).ne')
  have hLip' : ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 sigma, |renormLapse F Ol rl q-gamma q.1| ≤ G*q.2 := by
    intro q hq
    have hh := hLip q hq
    rw [(hMatch q.1 ⟨hq.1.1,hq.1.2.trans_lt huTop.2⟩).2.1] at hh
    exact hh
  obtain ⟨delta,hd,hBoot⟩ := local_bootstrap_lapse_energy (p := p) (lam := lam) (theta := fun q => renormDvPhi F rl pl q-renormDvPhi E rb pb q) (omega := omega) huTop.1 huTop.2 hsigma.1 hC.le hgc hbc hg hLip'
    (fun q hq => by simpa only [Nat.reduceAdd,Nat.reduceMul,Nat.cast_ofNat] using (hEst q hq).2.2.2)
  refine ⟨sigma,hsigma,C,hC,omega,hKF,fun q hq => ⟨hrvl q hq,hrvb q hq⟩,?_,delta,hd,?_⟩
  · simpa only [Nat.reduceAdd,Nat.reduceMul,Nat.cast_ofNat] using hEst
  · intro q hq
    have hqK : q ∈ Icc (-vStar) uTop ×ˢ Icc 0 sigma := ⟨hq.1,hq.2.1,hq.2.2.trans hd.2⟩
    have hupper := bpPertA_edge_blueshift hl (neg_pos.mpr hΛ).le hq.1.1 hq.2.1
      (fun t ht z hz => hKF ⟨⟨ht.1,ht.2.trans hq.1.2⟩,hz.1,hz.2.trans hqK.2.2⟩)
      (fun t ht z hz => hrho.trans_le (hrl (t,z) ⟨⟨ht.1,ht.2.trans hq.1.2⟩,hz.1,hz.2.trans hqK.2.2⟩))
      (fun t ht z hz => hrvl (t,z) ⟨⟨ht.1,ht.2.trans hq.1.2⟩,hz.1,hz.2.trans hqK.2.2⟩)
      (fun t ht => ⟨(hMatch t ⟨ht.1,ht.2.trans_lt (hq.1.2.trans_lt huTop.2)⟩).1,
        (hMatch t ⟨ht.1,ht.2.trans_lt (hq.1.2.trans_lt huTop.2)⟩).2.1⟩)
      (normalized_cone_dv hl hsigma.1 (fun t ht => hKF ⟨⟨le_rfl,huTop.1⟩,ht⟩)
        (fun v hv => (hdata.2 v ⟨hv.1,hv.2.trans hsigma.2⟩).2.2.1) q.2 hqK.2)
    refine ⟨hrvl q hqK,?_,(hBoot q hq).1,(hBoot q hq).2⟩
    exact hupper.2.2.trans (by nlinarith only [Real.exp_pos (-b q.1)])

end CriticalCollapse.BpChainB
