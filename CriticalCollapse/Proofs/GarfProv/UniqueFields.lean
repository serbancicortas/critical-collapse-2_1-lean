module

public import CriticalCollapse.Proofs.GarfProv.Solves
public import CriticalCollapse.Proofs.GarfProv.Scalar
public import CriticalCollapse.Proofs.Ident.DvLogGamma

@[expose] public section

namespace CriticalCollapse.GarfProv

open Set GarfExact DoubleNull Model2

/-- Graph node P:garfinkle-approximation-proposition#uniqueness-in-center-gauge
(GARFUNIQ-CLOSE L101-L122): the radius is fixed by the wave equation and the
outgoing centre gauge together with the zero centre radius. -/
theorem unique_radius (c : ℝ) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 0 D0 Ω2 r φ)
    (hcen : HasCenterData D0 (phiCenterLog c) Ω2 r φ) : EqOn r radius D0 := by
  have hr : ContDiffOn ℝ 2 r D0 := hsol.2.2.2.1.of_le (by norm_num)
  have hw : ∀ p ∈ D0, partialU D0 (partialV D0 r) p = 0 := by
    intro p hp
    have hw := (hsol.2.2.2.2.2.2 p hp).2.1
    simp only [zero_mul] at hw
    linarith
  have hv : ∀ t : ℝ, t < 0 → partialV D0 r (t,t) = 1/2 :=
    fun t ht => (hcen.2 (t,t) ⟨le_rfl,ht⟩ rfl).1
  exact (GarfR.rGarFormula_characterization hr hw hv).2
    (fun t ht => (hcen.1 (t,t) ⟨le_rfl,ht⟩).2.mpr rfl)

/-- Graph node P:garfinkle-approximation-proposition#uniqueness-in-center-gauge
(GARFUNIQ-CLOSE L124-L178): the scalar equals the explicit scalar on all D0. -/
theorem unique_scalar (c : ℝ) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 0 D0 Ω2 r φ)
    (hcen : HasCenterData D0 (phiCenterLog c) Ω2 r φ) : EqOn φ (phi c) D0 := by
  have hr := unique_radius c hsol hcen
  have hrU (p : ℝ × ℝ) (hp : p ∈ D0) : partialU D0 r p = -(1/2) :=
    (eqOn_partialU hr hp).trans ((garfExact_radius_jet p).partials hp).1
  have hrV (p : ℝ × ℝ) (hp : p ∈ D0) : partialV D0 r p = 1/2 :=
    (eqOn_partialV hr hp).trans ((garfExact_radius_jet p).partials hp).2
  have hφ : ContDiffOn ℝ 2 φ D0 := hsol.2.2.2.2.1
  have hG : ContDiffOn ℝ 2 (phi c) D0 := (garfExact_solution c 2 le_rfl).2.2.2.2.1
  let w : ℝ × ℝ → ℝ := fun p => φ p - phi c p
  have hw : ContDiffOn ℝ 2 w D0 := hφ.sub hG
  have hU : EqOn (partialU D0 w) (fun p => partialU D0 φ p - partialU D0 (phi c) p) D0 :=
    fun p hp => partialU_sub (garfExact_uniqueDiff p hp)
      (hφ.differentiableOn (by norm_num) p hp) (hG.differentiableOn (by norm_num) p hp)
  have hV : EqOn (partialV D0 w) (fun p => partialV D0 φ p - partialV D0 (phi c) p) D0 :=
    fun p hp => partialV_sub (garfExact_uniqueDiff p hp)
      (hφ.differentiableOn (by norm_num) p hp) (hG.differentiableOn (by norm_num) p hp)
  have hUV : EqOn (partialU D0 (partialV D0 w))
      (fun p => partialU D0 (partialV D0 φ) p - partialU D0 (partialV D0 (phi c)) p) D0 := by
    intro p hp
    rw [eqOn_partialU hV hp]
    exact partialU_sub (garfExact_uniqueDiff p hp)
      (differentiableWithinAt_partialV hφ garfExact_uniqueDiff hp)
      (differentiableWithinAt_partialV hG garfExact_uniqueDiff hp)
  have heq : ∀ p ∈ D0, (p.2-p.1) * partialU D0 (partialV D0 w) p =
      (partialV D0 w p - partialU D0 w p) / 2 := by
    intro p hp
    have hE := (hsol.2.2.2.2.2.2 p hp).1
    rw [hr hp, hrU p hp, hrV p hp] at hE
    have hEG := (garfExact_waves c hp).1
    have hR := (garfExact_radius_jet p).partials hp
    rw [hR.1, hR.2] at hEG
    rw [hUV hp, hU hp, hV hp]
    dsimp only [radius] at hE hEG
    nlinarith [hE,hEG]
  have hc : ∀ t : ℝ, t < 0 → w (t,t) = 0 ∧
      partialU D0 w (t,t) = 0 ∧ partialV D0 w (t,t) = 0 := by
    intro t ht
    have hp : (t,t) ∈ D0 := ⟨le_rfl,ht⟩
    obtain ⟨-, hf, hfu, hfv, -⟩ := hcen.2 (t,t) hp rfl
    obtain ⟨-, hGf, hGu, hGv, -⟩ := (explicit_center c).2 (t,t) hp rfl
    refine ⟨sub_eq_zero.mpr (hf.trans hGf.symm), ?_, ?_⟩
    · rw [hU hp]
      exact sub_eq_zero.mpr (hfu.trans hGu.symm)
    · rw [hV hp]
      exact sub_eq_zero.mpr (hfv.trans hGv.symm)
  have hz := scalar_zero hw heq hc
  exact fun p hp => sub_eq_zero.mp (hz hp)

/-- Graph node P:garfinkle-approximation-proposition#uniqueness-in-center-gauge
(GARFUNIQ-CLOSE L190-L203): positive lapses with the same radius and scalar
agree by integrating the landed logarithmic Ray-v identity from Gamma. -/
theorem unique_lapse (c : ℝ) {Ω2 r φ : ℝ × ℝ → ℝ}
    (hsol : IsDoubleNullSolution 2 0 D0 Ω2 r φ)
    (hcen : HasCenterData D0 (phiCenterLog c) Ω2 r φ) : EqOn Ω2 (lapse c) D0 := by
  have hr := unique_radius c hsol hcen
  have hφ := unique_scalar c hsol hcen
  have hrV : EqOn (partialV D0 r) (fun _ => 1/2) D0 := fun p hp =>
    (eqOn_partialV hr hp).trans ((garfExact_radius_jet p).partials hp).2
  have hGV : EqOn (partialV D0 radius) (fun _ => 1/2) D0 :=
    fun p hp => ((garfExact_radius_jet p).partials hp).2
  have hQ : ContDiffOn ℝ 1 Ω2 D0 := hsol.2.2.1.of_le (by norm_num)
  have hQpos : ∀ p ∈ D0, 0 < Ω2 p := hsol.2.2.2.2.2.1
  have hG := garfExact_solution c 2 le_rfl
  have hQc : ContDiffOn ℝ 1 (fun p => 2 * Ω2 p) D0 := contDiffOn_const.mul hQ
  have hGc : ContDiffOn ℝ 1 (fun p => 2 * lapse c p) D0 :=
    contDiffOn_const.mul (hG.2.2.1.of_le (by norm_num))
  have hL := hQc.log (fun p hp => ne_of_gt (mul_pos (by norm_num) (hQpos p hp)))
  have hLG := hGc.log (fun p _ => ne_of_gt (mul_pos (by norm_num) (garfExact_lapse_pos c p).1))
  have hg : EqOn (fun p => Real.log (renormLapse D0 Ω2 r p))
      (fun p => Real.log (2 * Ω2 p)) D0 := by
    intro p hp
    dsimp only
    unfold renormLapse
    rw [hrV hp]
    congr 1
    ring
  have hgG : EqOn (fun p => Real.log (renormLapse D0 (lapse c) radius p))
      (fun p => Real.log (2 * lapse c p)) D0 := by
    intro p hp
    dsimp only
    unfold renormLapse
    rw [hGV hp]
    congr 1
    ring
  have hd : ∀ p ∈ D0, partialV D0 (fun q => Real.log (2 * Ω2 q)) p =
      partialV D0 (fun q => Real.log (2 * lapse c q)) p := by
    intro p hp
    have h1 := Ident.pDvLogGamma_fst hsol hp (show partialV D0 r p ≠ 0 by rw [hrV hp]; norm_num)
    have h2 := Ident.pDvLogGamma_fst hG hp (show partialV D0 radius p ≠ 0 by rw [hGV hp]; norm_num)
    rw [eqOn_partialV hg hp, hr hp, eqOn_partialV hφ hp, hrV hp] at h1
    rw [eqOn_partialV hgG hp, hGV hp] at h2
    exact h1.trans h2.symm
  let m : ℝ × ℝ → ℝ := fun p => Real.log (2 * Ω2 p) - Real.log (2 * lapse c p)
  have hmc : ContDiffOn ℝ 1 m D0 := hL.sub hLG
  have hmV : EqOn (partialV D0 m) (fun _ => 0) D0 := by
    intro p hp
    rw [partialV_sub (garfExact_uniqueDiff p hp)
      (hL.differentiableOn (by norm_num) p hp) (hLG.differentiableOn (by norm_num) p hp)]
    exact sub_eq_zero.mpr (hd p hp)
  intro p hp
  have hm : ∀ t ∈ Icc p.1 p.2, (p.1,t) ∈ D0 :=
    fun t ht => ⟨ht.1, ht.2.trans_lt hp.2⟩
  have hc := hmc.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hm
  have hder : ∀ t ∈ Ioo p.1 p.2, HasDerivAt (fun s => m (p.1,s)) 0 t := by
    intro t ht
    have hpt := hm t ⟨ht.1.le,ht.2.le⟩
    have hh := LocPos.hasDerivWithinAt_sliceV
      (hmc.differentiableOn (by norm_num) (p.1,t) hpt) hm
    rw [hmV hpt] at hh
    exact hh.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have he := GarfR.rGarFormula_sliceConstant hp.1 hc hder
  change m p = m (p.1,p.1) at he
  have hpc : (p.1,p.1) ∈ D0 := ⟨le_rfl,hp.1.trans_lt hp.2⟩
  have hcenQ := (hcen.2 (p.1,p.1) hpc rfl).2.2.2.2.1
  have hcenG := ((explicit_center c).2 (p.1,p.1) hpc rfl).2.2.2.2.1
  have hz : m p = 0 := by
    rw [he]
    dsimp only [m]
    rw [hcenQ,hcenG,sub_self]
  have hlog : Real.log (2 * Ω2 p) = Real.log (2 * lapse c p) := sub_eq_zero.mp hz
  have heq := Real.log_injOn_pos (mul_pos (by norm_num) (hQpos p hp))
    (mul_pos (by norm_num) (garfExact_lapse_pos c p).1) hlog
  linarith

end CriticalCollapse.GarfProv
