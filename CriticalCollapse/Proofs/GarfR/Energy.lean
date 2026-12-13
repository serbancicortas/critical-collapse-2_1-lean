module

public import CriticalCollapse.Proofs.GarfR.EnergyAlgebra
public import CriticalCollapse.Proofs.GarfEight.Explicit
public import CriticalCollapse.Proofs.Model2.Restrict
public import CriticalCollapse.Proofs.GT03.ConstraintPropagation

@[expose] public section

namespace CriticalCollapse.GarfR

open Set GarfExact DoubleNull

/-- Graph node RIA-EI (RI-GAPS-A L163-L178), intermediate source-ordered
identity with the mixed-partial commutator on an arbitrary solution domain. A is the incoming
scalar error and B is the outgoing scalar error. This does not assert the
reversed a,b clause of the current graph contract. The commutator is retained
so no boundary geometry is added to the source hypotheses. -/
theorem riaEi_sourceForm_withCommutator {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hsub : D ⊆ D0) (c : ℝ)
    {r φ : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 1 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hz : ∀ t : ℝ, (t,t) ∈ D → r (t,t) = 0)
    (hw : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p =
      -(partialU D r p * partialV D φ p) - partialV D r p * partialU D φ p)
    {p : ℝ × ℝ} (hp : p ∈ D) (hrp : 0 < r p) :
    let f := fun q => φ q - phi c q
    let A := partialU D f
    let B := partialV D f
    let qT := partialU D r p + 1/2
    let pT := partialV D r p - 1/2
    let lU := partialU D (fun q => Real.log (r q)) p -
      partialU D (fun q => Real.log (radius q)) p
    let lV := partialV D (fun q => Real.log (r q)) p -
      partialV D (fun q => Real.log (radius q)) p
    let gU := partialU D (phi c) p
    let gV := partialV D (phi c) p
    partialV D (fun q => (A q)^2) p - partialU D (fun q => (B q)^2) p +
      (A p-B p)^2/(2*r p) =
      energyErrorI (r p) (A p) (B p) qT pT + energyErrorII (A p) (B p) lU lV gU gV +
      2*A p*(partialV D (partialU D f) p-partialU D (partialV D f) p) := by
  have hpD : p ∈ D := hp
  have hp0 : p ∈ D0 := hsub hpD
  have hOff : p.1 < p.2 := by
    apply lt_of_le_of_ne hp0.1
    intro he
    have hdiag : (p.1,p.1) = p := by ext <;> simp [he]
    have hzero := hz p.1 (by simpa only [hdiag] using hpD)
    rw [hdiag] at hzero
    linarith
  have hrG : 0 < radius p := (garfExact_radius_sign hp0).2.1.mpr hOff
  obtain ⟨_, _, _, hrGc, hφGc, _, hwGc⟩ :=
    Model2.isDoubleNullSolution_mono (garfExact_solution c 2 (by norm_num)) hsub hD
  have hφG : ContDiffOn ℝ 2 (phi c) D := hφGc
  have hrd := hr.differentiableOn (by norm_num) p hpD
  have hrGd := hrGc.differentiableOn (by norm_num) p hpD
  have hφd := hφ.differentiableOn (by norm_num)
  have hφGd := hφG.differentiableOn (by norm_num)
  let f := fun q => φ q - phi c q
  have hf : ContDiffOn ℝ 2 f D := hφ.sub hφG
  have hU : EqOn (partialU D f) (fun q => partialU D φ q - partialU D (phi c) q) D := by
    intro q hq
    exact partialU_sub (hD q hq) (hφd q hq) (hφGd q hq)
  have hV : EqOn (partialV D f) (fun q => partialV D φ q - partialV D (phi c) q) D := by
    intro q hq
    exact partialV_sub (hD q hq) (hφd q hq) (hφGd q hq)
  have hUV : partialU D (partialV D f) p =
      partialU D (partialV D φ) p - partialU D (partialV D (phi c)) p := by
    rw [partialU_congr hV hpD]
    exact partialU_sub (hD p hpD)
      (differentiableWithinAt_partialV hφ hD hpD)
      (differentiableWithinAt_partialV hφG hD hpD)
  have hru : partialU D radius p = -(1/2) := by
    simpa [Jet] using partialU_eq_of_hasFDerivWithinAt
      (garfExact_radius_jet p).hasFDerivWithinAt (hD p hpD)
  have hrv : partialV D radius p = 1/2 := by
    simpa [Jet] using partialV_eq_of_hasFDerivWithinAt
      (garfExact_radius_jet p).hasFDerivWithinAt (hD p hpD)
  have hbg := (hwGc p hpD).1
  rw [hru, hrv] at hbg
  have hdiff := riaEi_differenceWave_algebra (r p) (radius p)
    (partialU D φ p) (partialV D φ p) (partialU D (phi c) p) (partialV D (phi c) p)
    (partialU D (partialV D φ) p) (partialU D (partialV D (phi c)) p)
    (partialU D r p) (partialV D r p) hrp.ne' hrG.ne' (by simpa only [neg_mul] using hw p hpD) (by nlinarith [hbg])
  have hlogU := GT03.partialU_log (hD p hpD) hrd hrp.ne'
  have hlogV := GT03.partialV_log (hD p hpD) hrd hrp.ne'
  have hlogGU := GT03.partialU_log (hD p hpD) hrGd hrG.ne'
  have hlogGV := GT03.partialV_log (hD p hpD) hrGd hrG.ne'
  rw [hru] at hlogGU
  rw [hrv] at hlogGV
  dsimp only
  change partialV D (fun q => (partialU D f q)^2) p -
    partialU D (fun q => (partialV D f q)^2) p + _ = _
  rw [partialV_sq (hD p hpD) (differentiableWithinAt_partialU hf hD hpD),
    partialU_sq (hD p hpD) (differentiableWithinAt_partialV hf hD hpD)]
  have hWave : 2*partialU D (partialV D f) p =
      (partialV D f p-partialU D f p)/(2*r p) -
      ((partialU D r p+1/2)*partialV D f p +
        (partialV D r p-1/2)*partialU D f p)/r p -
      ((partialU D (fun q => Real.log (r q)) p -
          partialU D (fun q => Real.log (radius q)) p)*partialV D (phi c) p +
        (partialV D (fun q => Real.log (r q)) p -
          partialV D (fun q => Real.log (radius q)) p)*partialU D (phi c) p) := by
    rw [hUV, hU hpD, hV hpD, hlogU, hlogV, hlogGU, hlogGV]
    convert hdiff using 1
    field_simp
    ring
  have hbase := riaEi_energy_algebra (r p) (partialU D f p) (partialV D f p)
    (partialU D r p+1/2) (partialV D r p-1/2)
    (partialU D (fun q => Real.log (r q)) p - partialU D (fun q => Real.log (radius q)) p)
    (partialV D (fun q => Real.log (r q)) p - partialV D (fun q => Real.log (radius q)) p)
    (partialU D (phi c) p) (partialV D (phi c) p) (partialU D (partialV D f) p)
    hrp.ne' hWave
  rw [← hbase]
  ring

/-- Graph node RIA-EI (RI-GAPS-A L163-L178), intermediate source-ordered
identity at interior points of an arbitrary solution domain. A is the incoming
scalar error and B is the outgoing scalar error. This does not assert the
reversed a,b clause of the current graph contract, or the boundary extension. -/
theorem riaEi_sourceForm_interior {D : Set (ℝ × ℝ)}
    (hD : UniqueDiffOn ℝ D) (hsub : D ⊆ D0) (c : ℝ)
    {r φ : ℝ × ℝ → ℝ} (hr : ContDiffOn ℝ 1 r D) (hφ : ContDiffOn ℝ 2 φ D)
    (hz : ∀ t : ℝ, (t,t) ∈ D → r (t,t) = 0)
    (hw : ∀ p ∈ D, 2*r p*partialU D (partialV D φ) p =
      -(partialU D r p * partialV D φ p) - partialV D r p * partialU D φ p)
    {p : ℝ × ℝ} (hp : p ∈ interior D) (hrp : 0 < r p) :
    let f := fun q => φ q - phi c q
    let A := partialU D f
    let B := partialV D f
    let qT := partialU D r p + 1/2
    let pT := partialV D r p - 1/2
    let lU := partialU D (fun q => Real.log (r q)) p -
      partialU D (fun q => Real.log (radius q)) p
    let lV := partialV D (fun q => Real.log (r q)) p -
      partialV D (fun q => Real.log (radius q)) p
    let gU := partialU D (phi c) p
    let gV := partialV D (phi c) p
    partialV D (fun q => (A q)^2) p - partialU D (fun q => (B q)^2) p +
      (A p-B p)^2/(2*r p) =
      energyErrorI (r p) (A p) (B p) qT pT + energyErrorII (A p) (B p) lU lV gU gV := by
  have hpD : p ∈ D := interior_subset hp
  have hφG : ContDiffOn ℝ 2 (phi c) D :=
    ((garfExact_smooth c).2.of_le (by norm_num)).mono hsub
  have hf : ContDiffOn ℝ 2 (fun q => φ q - phi c q) D := hφ.sub hφG
  have hc := partialU_partialV_comm hf hD hpD (subset_closure hp)
  have he := riaEi_sourceForm_withCommutator hD hsub c hr hφ hz hw hpD hrp
  dsimp only at he ⊢
  simpa only [← hc, sub_self, mul_zero, add_zero] using he

end CriticalCollapse.GarfR
