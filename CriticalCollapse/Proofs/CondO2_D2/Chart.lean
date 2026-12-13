module

public import CriticalCollapse.Proofs.CondO2_D2.Geometry
public import CriticalCollapse.Proofs.EpsChainB.PowerChartSolution
public import CriticalCollapse.Proofs.MiscBGB.FirstStripDomain
public import CriticalCollapse.Proofs.MiscBGB.FirstStripEpsilonChart

@[expose] public section

namespace CriticalCollapse.Cond.O2D2

open Set B0 Elem Geom NCData O2Chain MiscBGB EpsChainB

set_option autoImplicit false

/-- Restrict into the common first-strip chart before taking the difference
operators. This also covers points on the initial and matching rays. -/
theorem stripChart {n : ℕ} (hn : 4 ≤ n) {Λ uIn ε : ℝ}
    (hΛ : Λ < 0) (he : 0 < ε) (he16 : ε ≤ 1 / 16) (hu : uIn < uEps ε) :
    let c := b0c n
    let S := RrChainC.firstStrip c Λ uIn ε
    let T := firstStripV n c Λ uIn ε
    let inv := fun z : ℝ × ℝ => (z.1, b0vOfV n z.2)
    let d := cEps c ε
    (∀ p ∈ S, p.2 < 0 ∧ toUV n p ∈ T ∧ inv (toUV n p) = p) ∧
    UniqueDiffOn ℝ T ∧
    ∀ {D : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ},
      S ⊆ D → ContDiffOn ℝ 1 f D →
      ∀ p ∈ S,
        partialU T (f ∘ inv) (toUV n p) = partialU D f p ∧
        partialV T (f ∘ inv) (toUV n p) = chartVPartial n (c^2) D f p ∧
        vEpsFactor n ε (toUV n p).2 * partialV T (f ∘ inv) (toUV n p) =
          chartVPartial (RrChainC.firstStripIndex c ε) (d^2) D f p := by
  intro c S T inv d
  have hc : c^2 = 1 - 1 / (2 * (n : ℝ)) := b0Par_c_sq n hn
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hce : d ≠ 0 := by
    have hc₀ : 0 < c^2 := (by norm_num : (0 : ℝ) < 7/8).trans_le
      (o2J2_positiveGap n hn c hc).1
    exact mul_ne_zero (by linarith only [he16]) (by intro h; simp [h] at hc₀)
  have hSeam := vCurveEps_neg c Λ ε (uEps ε) hΛ hce (uEps_neg he)
  have hSneg (p : ℝ × ℝ) (hp : p ∈ S) : p.2 < 0 := hp.2.trans_lt hSeam
  have hTC : T = firstStripCommonDomain n c Λ ε uIn := by
    change toUV n '' S = _
    unfold firstStripCommonDomain
    congr 1
    ext p
    exact ⟨fun hp => ⟨⟨hp.1.1, hp.1.2.1⟩, hp.1.2.2.1, hp.2⟩,
      fun hp => ⟨⟨hp.1.1, hp.1.2, hp.2.1, hp.2.2.trans hSeam.le⟩, hp.2.2⟩⟩
  have hT : UniqueDiffOn ℝ T := hTC ▸ (firstStripCommonDomain_geometry hn hc hΛ he he16 hu).1
  let m := 1 / (2 * (n : ℝ))
  have hm : 0 < m := by dsimp only [m]; positivity
  have hchart : ∀ p ∈ S, negativePowerChart m p.2 = b0Vchart n p.2 := by
    intro p hp
    simp only [negativePowerChart, b0Vchart, m, abs_of_neg (hSneg p hp)]
  have hImage : (fun p : ℝ × ℝ => (p.1, negativePowerChart m p.2)) '' S = T :=
    image_congr (fun p hp => Prod.ext rfl (hchart p hp))
  let rep := negativePowerChart_nullReparam hm hSneg 2
  have hSD : UniqueDiffOn ℝ S := rep.symm.uniqueDiffOn_image (by norm_num) (hImage ▸ hT)
  have hInv (p : ℝ × ℝ) (hp : p ∈ S) : inv (toUV n p) = p :=
    Prod.ext rfl ((background_power_chart 2 hn).leftInvOn (hSneg p hp))
  refine ⟨fun p hp => ⟨hSneg p hp, ⟨p, hp, rfl⟩, hInv p hp⟩, hT, ?_⟩
  intro D f hsub hf p hp
  have hpT : toUV n p ∈ T := ⟨p, hp, rfl⟩
  have hFD := hf.differentiableOn one_ne_zero p (hsub hp)
  have h := negativePowerChart_partials hm hSneg hSD hp (hFD.mono hsub)
  simp only [hImage, hchart p hp] at h
  have hw : EqOn (f ∘ fun z : ℝ × ℝ => (z.1, negativePowerChart m⁻¹ z.2)) (f ∘ inv) T := by
    rintro z ⟨q, hq, rfl⟩
    have hneg : b0Vchart n q.2 < 0 := b0Vchart_neg (hSneg q hq)
    have hinv : m⁻¹ = 2 * (n : ℝ) := by simp [m]
    simp only [Function.comp_apply, toUV, inv, hinv,
      negativePowerChart, b0vOfV, abs_of_neg hneg]
  rw [← DoubleNull.partialU_congr hw hpT, ← DoubleNull.partialV_congr hw hpT]
  change partialU T _ (toUV n p) = _ ∧ partialV T _ (toUV n p) = _ at h
  have hpow : (m * (-p.2) ^ (m - 1))⁻¹ = 2 * (n : ℝ) * |p.2| ^ (c^2) := by
    have hexp : m - 1 = -(c^2) := by rw [hc]; dsimp [m]; ring
    rw [hexp, abs_of_neg (hSneg p hp), Real.rpow_neg (by linarith [hSneg p hp]), mul_inv]
    simp [m]
  rw [h.1, h.2, hpow, Model2.partialU_subset hsub hSD hp hFD,
    Model2.partialV_subset hsub hSD hp hFD]
  refine ⟨rfl, rfl, ?_⟩
  have hi : RrChainC.firstStripIndex c ε = nEps n ε := by
    unfold RrChainC.firstStripIndex NCData.nEps cEps
    rw [mul_pow, hc]
  rw [← mul_assoc, ← background_chart_power_weight hn p.2]
  change (vEpsFactor n ε (b0Vchart n p.2) *
    (2 * (n : ℝ) * |b0Vchart n p.2| ^ (2 * (n : ℝ) - 1))) * partialV D f p = _
  rw [firstStrip_own_chart_jacobian hn (hSneg p hp), chartVPartial, hi]

/-- The closed first strip has unique derivatives in the original null
coordinates, including at its initial edge and matching corner. -/
theorem stripUniqueDiff {n : ℕ} (hn : 4 ≤ n) {Λ uIn ε : ℝ}
    (hΛ : Λ < 0) (he : 0 < ε) (he16 : ε ≤ 1 / 16) (hu : uIn < uEps ε) :
    UniqueDiffOn ℝ (RrChainC.firstStrip (b0c n) Λ uIn ε) := by
  obtain ⟨hMap, hT, _⟩ := stripChart hn hΛ he he16 hu
  let m := 1 / (2 * (n : ℝ))
  have hm : 0 < m := by
    have hn' : 0 < n := by omega
    dsimp only [m]
    positivity
  have hv p hp := (hMap p hp).1
  let rep := negativePowerChart_nullReparam hm hv 2
  have hImage : (fun p : ℝ × ℝ => (p.1, negativePowerChart m p.2)) ''
      RrChainC.firstStrip (b0c n) Λ uIn ε =
      firstStripV n (b0c n) Λ uIn ε := by
    change (fun p : ℝ × ℝ => (p.1, negativePowerChart m p.2)) '' _ = toUV n '' _
    exact image_congr (fun p hp => Prod.ext rfl (by
      simp only [negativePowerChart, b0Vchart, m, abs_of_neg (hv p hp), toUV]))
  exact rep.symm.uniqueDiffOn_image (by norm_num) (hImage ▸ hT)

/-- Interpret the primitive difference operators in the interface in
terms of the original null derivatives of the two solutions. -/
theorem stripDifferences {n : ℕ} (hn : 4 ≤ n) {Λ uIn ε : ℝ}
    (hΛ : Λ < 0) (he : 0 < ε) (he16 : ε ≤ 1 / 16) (hu : uIn < uEps ε)
    {D DB : Set (ℝ × ℝ)} {Ω r φ Ωe re φe rb φb : ℝ × ℝ → ℝ}
    (hSol : IsDoubleNullSolution 3 Λ DB Ω r φ)
    (hSole : IsDoubleNullSolution 3 Λ D Ωe re φe)
    (hr : r = rb ∘ toUV n) (hφ : φ = φb ∘ toUV n) :
    let c := b0c n
    let S := RrChainC.firstStrip c Λ uIn ε
    let T := firstStripV n c Λ uIn ε
    let inv := fun z : ℝ × ℝ => (z.1, b0vOfV n z.2)
    let d := cEps c ε
    let R := re ∘ inv
    let Φ := φe ∘ inv
    let scaled := fun z => (1 - ε) * φb z
    S ⊆ DB → S ⊆ D → ∀ p ∈ S,
      let z := toUV n p
      z ∈ T ∧ inv z = p ∧ R z - rb z = re p - r p ∧
      differenceU T R rb z = partialU D re p - partialU DB r p ∧
      differenceU T Φ scaled z = partialU D φe p - (1 - ε) * partialU DB φ p ∧
      differenceV T n ε Φ scaled z =
        chartVPartial (RrChainC.firstStripIndex c ε) (d^2) D φe p -
          (1 - ε) * chartVPartial n (c^2) DB φ p := by
  intro c S T inv d R Φ scaled hSB hSE p hp z
  obtain ⟨hMap, _, hDeriv⟩ := stripChart hn hΛ he he16 hu
  obtain ⟨_, hz, hinv⟩ := hMap p hp
  have hRad : EqOn (r ∘ inv) rb T := by
    rintro _ ⟨q, hq, rfl⟩
    rw [Function.comp_apply, show inv (toUV n q) = q from (hMap q hq).2.2, hr]
    rfl
  let ψ := fun q => (1 - ε) * φ q
  have hPhi : EqOn (ψ ∘ inv) scaled T := by
    rintro _ ⟨q, hq, rfl⟩
    rw [Function.comp_apply, show inv (toUV n q) = q from (hMap q hq).2.2]
    simp only [ψ, scaled, hφ, Function.comp_apply]
  have hRay := hDeriv hSE (hSole.2.2.2.1.of_le (by norm_num)) p hp
  have hBgRay := hDeriv hSB (hSol.2.2.2.1.of_le (by norm_num)) p hp
  have hScalar := hDeriv hSE (hSole.2.2.2.2.1.of_le (by norm_num)) p hp
  have hΦ1 : ContDiffOn ℝ 1 φ DB := hSol.2.2.2.2.1.of_le (by norm_num)
  have hψ1 : ContDiffOn ℝ 1 ψ DB := contDiffOn_const.mul hΦ1
  have hBgScalar := hDeriv hSB hψ1 p hp
  have hΦd := hΦ1.differentiableOn one_ne_zero p (hSB hp)
  refine ⟨hz, hinv, ?_, ?_, ?_, ?_⟩
  · change re (inv z) - rb z = _
    rw [show inv z = p from hinv, hr]
    rfl
  · change partialU T R z - partialU T rb z = _
    rw [← DoubleNull.partialU_congr hRad hz,
      show partialU T R z = partialU D re p from hRay.1,
      show partialU T (r ∘ inv) z = partialU DB r p from hBgRay.1]
  · change partialU T Φ z - partialU T scaled z = _
    rw [← DoubleNull.partialU_congr hPhi hz,
      show partialU T Φ z = partialU D φe p from hScalar.1,
      show partialU T (ψ ∘ inv) z = partialU DB ψ p from hBgScalar.1]
    rw [GT03.partialU_const_mul _ (hSol.2.1 p (hSB hp)) hΦd]
  · change vEpsFactor n ε z.2 * partialV T Φ z - partialV T scaled z = _
    rw [← DoubleNull.partialV_congr hPhi hz,
      show vEpsFactor n ε z.2 * partialV T Φ z = _ from hScalar.2.2,
      show partialV T (ψ ∘ inv) z = _ from hBgScalar.2.1]
    simp only [chartVPartial, ψ]
    rw [GT03.partialV_const_mul _ (hSol.2.1 p (hSB hp)) hΦd]
    ring

end CriticalCollapse.Cond.O2D2
