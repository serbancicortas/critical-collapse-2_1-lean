module

public import CriticalCollapse.Proofs.B0x287.Covering
public import CriticalCollapse.Proofs.B0x287.GaugeAnalysis
public import CriticalCollapse.Model.DomainOfDependence
public import CriticalCollapse.Model.InitialCone
public import CriticalCollapse.Model.CenterLine

@[expose] public section

namespace CriticalCollapse.B0x287

open Set Filter Topology B0 DoubleNull

/-- The outgoing radius gauge F(V)=2r(u_in,V),. -/
noncomputable def gaugeF (uIn : ℝ) (r : ℝ × ℝ → ℝ) (V : ℝ) : ℝ := 2 * r (uIn, V)

/-- The centre label f(u)=F(V_Gamma(u)),. -/
noncomputable def gaugef (n : ℕ) (uIn : ℝ) (r : ℝ × ℝ → ℝ) (u : ℝ) : ℝ :=
  gaugeF uIn r (b0VGamma n u)

/-- The gauge coordinate map Psi=(f,F),. -/
noncomputable def gaugePsi (n : ℕ) (uIn : ℝ) (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (gaugef n uIn r p.1, gaugeF uIn r p.2)

/-- The source solution domain in model gauge,. -/
def gaugeD (rIn vStar : ℝ) : Set (ℝ × ℝ) :=
  domainOfDependence rIn ∩ {p | p.1 < vStar}

/-- The inverse gauge coordinate map, and L.466. -/
noncomputable def gaugeInverse (n : ℕ) (uIn V0 : ℝ) (r : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  (Function.invFunOn (gaugef n uIn r) (Ico uIn 0) p.1,
    Function.invFunOn (gaugeF uIn r) (Icc (b0VGamma n uIn) V0) p.2)

/-- The radius in model gauge,. -/
noncomputable def gaugeRadius (n : ℕ) (uIn V0 : ℝ) (r : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  r (gaugeInverse n uIn V0 r p)

/-- The scalar in model gauge,. -/
noncomputable def gaugeScalar (n : ℕ) (uIn V0 : ℝ) (r φ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ := φ (gaugeInverse n uIn V0 r p)

/-- The squared lapse in model gauge, and L.466. -/
noncomputable def gaugeLapse (n : ℕ) (uIn V0 : ℝ) (Ω2 r : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  Ω2 (gaugeInverse n uIn V0 r p) /
    (derivWithin (gaugef n uIn r) (Ico uIn 0) (gaugeInverse n uIn V0 r p).1 *
      derivWithin (gaugeF uIn r) (Icc (b0VGamma n uIn) V0) (gaugeInverse n uIn V0 r p).2)

/-- Graph node B0-GAUGE: assemble the three
open step conclusions, stated directly, into the four source clauses. The interval
inverse function argument supplies the actual diffeomorphisms from the derivative
clauses of F-f-diffeo; the image and model-field clauses retain their entire inputs. -/
theorem b0Gauge_of_inputs {n : ℕ} {uIn V0 Vflat : ℝ} {Ω2 r φ : ℝ × ℝ → ℝ}
    (huIn : uIn < 0) (hVflat : Vflat ∈ Ioc 0 V0)
    (hB0GAUGEFfDiffeo :
      let F := gaugeF uIn r
      let f := gaugef n uIn r
      let Vin := b0VGamma n uIn
      ContDiffOn ℝ 4 F (Icc Vin V0) ∧
      (∀ V ∈ Icc Vin V0,
        derivWithin F (Icc Vin V0) V = 2 * partialV (b0P n uIn V0) r (uIn, V) ∧
          0 < derivWithin F (Icc Vin V0) V) ∧
      F Vin = 0 ∧
      (∀ k : ℕ, ContDiffOn ℝ k f (Ico uIn 0)) ∧
      (∀ u ∈ Ico uIn 0, 1 ≤ derivWithin f (Ico uIn 0) u) ∧
      derivWithin f (Ico uIn 0) uIn = 1 ∧
      Tendsto f (𝓝[<] 0) (𝓝 (F 0)) ∧
      Tendsto (derivWithin f (Ico uIn 0)) (𝓝[<] 0) atTop)
    (hB0GAUGEPsiImage :
      let F := gaugeF uIn r
      let f := gaugef n uIn r
      let Ψ := gaugePsi n uIn r
      let vStar := F 0
      let rIn := F Vflat / 2
      let D := gaugeD rIn vStar
      Ψ '' b0P n uIn Vflat = D ∧
      Ψ '' {p ∈ b0P n uIn Vflat | p.1 = uIn} = initialCone rIn ∧
      Ψ '' gammaP n uIn = centerLine ∩ D ∧
      Tendsto (fun u => (f u, F (b0VGamma n u))) (𝓝[<] 0) (𝓝 (vStar, vStar)) ∧
      Ψ '' coneC0minus uIn = {p ∈ D | p.2 = vStar} ∧
      (fun V => (vStar, F V)) '' Icc 0 Vflat =
        {p : ℝ × ℝ | p.1 = vStar ∧ p.2 ∈ Icc vStar (2 * rIn)})
    (hB0GAUGEModelFields :
      let rIn := gaugeF uIn r Vflat / 2
      let D := gaugeD rIn (gaugeF uIn r 0)
      ContDiffOn ℝ 3 (gaugeLapse n uIn V0 Ω2 r) D ∧
      ContDiffOn ℝ 4 (gaugeRadius n uIn V0 r) D ∧
      ContDiffOn ℝ 3 (gaugeScalar n uIn V0 r φ) D ∧
      (∀ v ∈ Icc 0 (2 * rIn), gaugeRadius n uIn V0 r (0, v) = v / 2) ∧
      ∀ p ∈ D, 0 ≤ gaugeRadius n uIn V0 r p ∧
        (gaugeRadius n uIn V0 r p = 0 ↔ p ∈ centerLine)) :
    let F := gaugeF uIn r
    let f := gaugef n uIn r
    let Ψ := gaugePsi n uIn r
    let Vin := b0VGamma n uIn
    let vStar := F 0
    let rIn := F Vflat / 2
    let D := gaugeD rIn vStar
    IsIncrDiffeoOn 4 F (Function.invFunOn F (Icc Vin V0)) (Icc Vin V0) (F '' Icc Vin V0) ∧
    (∀ k : ℕ, 1 ≤ k →
      IsIncrDiffeoOn k f (Function.invFunOn f (Ico uIn 0)) (Ico uIn 0) (Ico 0 vStar)) ∧
    (0 < vStar ∧ vStar < 2 * rIn ∧
      Ψ '' b0P n uIn Vflat = D ∧
      Ψ '' {p ∈ b0P n uIn Vflat | p.1 = uIn} = initialCone rIn ∧
      Ψ '' gammaP n uIn = centerLine ∩ D ∧
      Tendsto (fun u => (f u, F (b0VGamma n u))) (𝓝[<] 0) (𝓝 (vStar, vStar)) ∧
      Ψ '' coneC0minus uIn = {p ∈ D | p.2 = vStar} ∧
      (fun V => (vStar, F V)) '' Icc 0 Vflat =
        {p : ℝ × ℝ | p.1 = vStar ∧ p.2 ∈ Icc vStar (2 * rIn)}) ∧
    (ContDiffOn ℝ 3 (gaugeLapse n uIn V0 Ω2 r) D ∧
      ContDiffOn ℝ 4 (gaugeRadius n uIn V0 r) D ∧
      ContDiffOn ℝ 3 (gaugeScalar n uIn V0 r φ) D ∧
      (∀ v ∈ Icc 0 (2 * rIn), gaugeRadius n uIn V0 r (0, v) = v / 2) ∧
      ∀ p ∈ D, 0 ≤ gaugeRadius n uIn V0 r p ∧
        (gaugeRadius n uIn V0 r p = 0 ↔ p ∈ centerLine)) := by
  intro F f Ψ Vin vStar rIn D
  obtain ⟨hF, hFder, hF0, hf, hfder, _, hflim, _⟩ := hB0GAUGEFfDiffeo
  have hVin : Vin < 0 := b0Vchart_neg huIn
  have hVinV0 : Vin < V0 := hVin.trans (hVflat.1.trans_le hVflat.2)
  have hnt : (Icc Vin V0).Nontrivial := ⟨Vin, left_mem_Icc.mpr hVinV0.le,
    V0, right_mem_Icc.mpr hVinV0.le, hVinV0.ne⟩
  have hFd := Model2.isIncrDiffeoOn_of_contDiffOn_derivWithin_pos
    ordConnected_Icc hnt hF (by norm_num) (fun V hV => (hFder V hV).2)
  have hf0 : f uIn = 0 := hF0
  have hfd : ∀ k : ℕ, 1 ≤ k →
      IsIncrDiffeoOn k f (Function.invFunOn f (Ico uIn 0)) (Ico uIn 0) (Ico 0 vStar) :=
    fun k hk => gauge_halfOpen_diffeo huIn hk (hf k) hfder hf0 hflim
  have huMid : uIn / 2 ∈ Ico uIn 0 := ⟨by linarith, by linarith⟩
  have hvs : 0 < vStar := by
    have h1 := (hfd 1 le_rfl).strictMonoOn ⟨le_rfl, huIn⟩ huMid (by linarith)
    have h2 := (hfd 1 le_rfl).mapsTo huMid
    rw [hf0] at h1
    exact h1.trans h2.2
  have hvr : vStar < 2 * rIn := by
    have h0 : (0 : ℝ) ∈ Icc Vin V0 := ⟨hVin.le, hVflat.1.le.trans hVflat.2⟩
    have hflat : Vflat ∈ Icc Vin V0 := ⟨hVin.le.trans hVflat.1.le, hVflat.2⟩
    have h := hFd.strictMonoOn h0 hflat hVflat.1
    change F 0 < 2 * (F Vflat / 2)
    linarith
  exact ⟨hFd, hfd, ⟨hvs, hvr, hB0GAUGEPsiImage⟩, hB0GAUGEModelFields⟩

end CriticalCollapse.B0x287
