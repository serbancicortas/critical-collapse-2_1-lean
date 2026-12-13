module

public import CriticalCollapse.Proofs.Bpx292.GaugeDiffeo
public import CriticalCollapse.Proofs.Bpx292.Exterior
public import CriticalCollapse.Proofs.Bpx292.Transport
public import CriticalCollapse.Proofs.Bpx292.Bar
public import CriticalCollapse.Proofs.DoubleNull.GT32

@[expose] public section
namespace CriticalCollapse.Bpx292
open Set Filter Topology DoubleNull

/-- Graph node BP-GAUGE, covariance and scalar-mass clauses
: the actual source bar fields solve the
same C3 system on the closed exterior domain; Hawking mass and the sign
of the outgoing radius derivative agree with the original development.
The incoming map is the common background gauge. -/
theorem bpGauge_covariance_of_domain {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (lam : ℝ) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar lam) D Ω2 r φ)
    (hDu : ∀ p ∈ D, p.1 < vStar) :
    IsDoubleNullSolution 3 Λ (barD r0 vStar D) (barO r0 vStar Ω2)
      (barPull r0 vStar r) (barPull r0 vStar φ) ∧
    (∀ p ∈ D, vStar ≤ p.2 →
      hawkingMass Λ (barD r0 vStar D) (barO r0 vStar Ω2)
        (barPull r0 vStar r) (barMap r0 vStar p) = hawkingMass Λ D Ω2 r p ∧
      SignType.sign (partialV (barD r0 vStar D) (barPull r0 vStar r) (barMap r0 vStar p)) =
        SignType.sign (partialV D r p) ∧
      partialV (barD r0 vStar D) (barPull r0 vStar r) (barMap r0 vStar p) = partialV D r p ∧
      partialV (barD r0 vStar D) (barPull r0 vStar φ) (barMap r0 vStar p) = partialV D φ p ∧
      barTheta r0 vStar D r φ (barMap r0 vStar p) = Model2.renormDvPhi D r φ p ∧
      barG r0 vStar D Ω2 r (barMap r0 vStar p) *
        derivWithin (incomingGauge r0 vStar) (Ico 0 vStar) p.1 = Model2.renormLapse D Ω2 r p) := by
  obtain ⟨hf, -⟩ := bpGauge_diffeomorphism hΛ hvStar.1 hvStar.2 hm0.1 hD₀Dom
  have hg : IsIncrDiffeoOn 4 (fun v : ℝ => v - vStar) (fun v => v + vStar)
      (Icc vStar (2 * R)) (Icc 0 (2 * R - vStar)) := by
    refine ⟨ordConnected_Icc, ordConnected_Icc,
      ⟨vStar, ⟨le_rfl, hvStar.2.le⟩, 2 * R, ⟨hvStar.2.le, le_rfl⟩, hvStar.2.ne⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v hv; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · intro v hv; exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
    · intro v _; dsimp; ring
    · intro v _; dsimp; ring
    · fun_prop
    · fun_prop
    · intro v hv w hw hvw; dsimp; linarith
  have hgd : ∀ v ∈ Icc vStar (2 * R),
      derivWithin (fun t : ℝ => t - vStar) (Icc vStar (2 * R)) v = 1 := by
    intro v hv
    simpa using ((hasDerivAt_id v).sub_const vStar).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hvStar.2 v hv)
  let E := D ∩ {p | vStar ≤ p.2}
  obtain ⟨-, hs, hpartials⟩ := bpGauge_exterior hvStar.2 hm.1
  have hsub : E ⊆ Ico 0 vStar ×ˢ Icc vStar (2 * R) := by
    intro p hp
    have hT := hm.1.2.1 hp.1
    exact ⟨⟨hT.1, hDu p hp.1⟩, hp.2, hT.2.2⟩
  have hr : ∀ q ∈ E, barPull r0 vStar r (incomingGauge r0 vStar q.1, q.2 - vStar) = r q := by
    intro q hq
    dsimp only [barPull]
    rw [hf.leftInvOn (hsub hq).1, sub_add_cancel]
  have hφ : ∀ q ∈ E, barPull r0 vStar φ (incomingGauge r0 vStar q.1, q.2 - vStar) = φ q := by
    intro q hq
    dsimp only [barPull]
    rw [hf.leftInvOn (hsub hq).1, sub_add_cancel]
  have hΩ : ∀ q ∈ E, barO r0 vStar Ω2 (incomingGauge r0 vStar q.1, q.2 - vStar) =
      Ω2 q / (derivWithin (incomingGauge r0 vStar) (Ico 0 vStar) q.1 *
        derivWithin (fun t : ℝ => t - vStar) (Icc vStar (2 * R)) q.2) := by
    intro q hq
    dsimp only [barO, barPull]
    rw [hf.leftInvOn (hsub hq).1, sub_add_cancel, hgd q.2 (hsub hq).2, mul_one]
  have G := gt32_nullReparamCovariance (k := 3) (Λ := Λ) hf hg hsub
    (show barD r0 vStar D = (fun q : ℝ × ℝ => (incomingGauge r0 vStar q.1, q.2 - vStar)) '' E from rfl)
    hr hφ hΩ
  have hbar := G.1.mpr hs
  have Rn : IsNullReparam 4 (incomingGauge r0 vStar) (incomingInverse r0 vStar)
      (fun v : ℝ => v - vStar) (fun v => v + vStar)
      (Ico 0 vStar) (Ico (-vStar) 0) (Icc vStar (2 * R)) (Icc 0 (2 * R - vStar))
      E (barD r0 vStar D) := ⟨hf, hg, hsub, rfl⟩
  have hgi : ∀ v ∈ Icc 0 (2 * R - vStar),
      derivWithin (fun t : ℝ => t + vStar) (Icc 0 (2 * R - vStar)) v = 1 := by
    intro v hv
    simpa using ((hasDerivAt_id v).add_const vStar).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc (by linarith [hvStar.2] : 0 < 2 * R - vStar) v hv)
  refine ⟨hbar, ?_⟩
  intro p hp hpe
  have he : p ∈ E := ⟨hp, hpe⟩
  have him := Rn.mem_image he
  have hinv : (incomingInverse r0 vStar (barMap r0 vStar p).1,
      (barMap r0 vStar p).2 + vStar) = p := him.2
  have hchain := partials_of_reparam Rn (by norm_num : 1 ≤ 3) hbar.2.1 him.1
  have hrdiff : DifferentiableWithinAt ℝ r E
      (incomingInverse r0 vStar (barMap r0 vStar p).1, (barMap r0 vStar p).2 + vStar) := by
    rw [hinv]
    exact hs.2.2.2.1.differentiableOn (by norm_num) p he
  have hφdiff : DifferentiableWithinAt ℝ φ E
      (incomingInverse r0 vStar (barMap r0 vStar p).1, (barMap r0 vStar p).2 + vStar) := by
    rw [hinv]
    exact hs.2.2.2.2.1.differentiableOn (by norm_num) p he
  have hvr := (hchain.1 hrdiff).2.2
  have hvφ := (hchain.1 hφdiff).2.2
  rw [him.2, hgi _ (Rn.mem him.1).2.2.2, one_mul] at hvr hvφ
  change partialV (barD r0 vStar D) (barPull r0 vStar r) (barMap r0 vStar p) = partialV E r p at hvr
  change partialV (barD r0 vStar D) (barPull r0 vStar φ) (barMap r0 vStar p) = partialV E φ p at hvφ
  have hvrD := hvr.trans (hpartials p he).2.1
  have hvφD := hvφ.trans (Model2.partialV_subset (inter_subset_left : E ⊆ D) hs.2.1 he
    (hm.1.2.2.2.2.2.1.2.2.2.2.1.differentiableOn (by norm_num) p hp))
  have hrp : barPull r0 vStar r (barMap r0 vStar p) = r p := hr p he
  obtain ⟨hmass, hsign⟩ := G.2.2.1 hs p he
  refine ⟨hmass.trans (hpartials p he).2.2,
    hsign.trans (congrArg SignType.sign (hpartials p he).2.1), hvrD, hvφD, ?_, ?_⟩
  · dsimp only [barTheta, Model2.renormDvPhi]
    rw [hvrD, hvφD, hrp]
  · have hΩp := hΩ p he
    rw [hgd p.2 (hsub he).2, mul_one] at hΩp
    change barO r0 vStar Ω2 (barMap r0 vStar p) =
      Ω2 p / derivWithin (incomingGauge r0 vStar) (Ico 0 vStar) p.1 at hΩp
    dsimp only [barG, Model2.renormLapse]
    rw [hvrD, hΩp, div_mul_eq_mul_div, div_mul_cancel₀ _ (hf.derivWithin_pos (by norm_num) (hsub he).1).ne']

/-- Graph node BP-GAUGE, covariance
from the pending root's background: reduction supplies the exterior domain. -/
theorem bpGauge_covariance {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2 * R)) {φ₀ : ℝ → ℝ}
    {D₀ : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev : ℝ × ℝ → ℝ}
    (hD₀Dom : D₀ = {p ∈ domainOfDependence R | p.1 < vStar})
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hblow : Tendsto (fun s => φ0Dev (s, s)) (𝓝[<] vStar) atTop)
    (lam : ℝ) {D : Set (ℝ × ℝ)} {Ω2 r φ : ℝ × ℝ → ℝ}
    (hm : IsMaximalDevelopment 3 Λ R (phiLam φ₀ vStar lam) D Ω2 r φ) :
    IsDoubleNullSolution 3 Λ (barD r0 vStar D) (barO r0 vStar Ω2)
      (barPull r0 vStar r) (barPull r0 vStar φ) ∧
    (∀ p ∈ D, vStar ≤ p.2 →
      hawkingMass Λ (barD r0 vStar D) (barO r0 vStar Ω2)
        (barPull r0 vStar r) (barMap r0 vStar p) = hawkingMass Λ D Ω2 r p ∧
      SignType.sign (partialV (barD r0 vStar D) (barPull r0 vStar r) (barMap r0 vStar p)) =
        SignType.sign (partialV D r p) ∧
      partialV (barD r0 vStar D) (barPull r0 vStar r) (barMap r0 vStar p) = partialV D r p ∧
      partialV (barD r0 vStar D) (barPull r0 vStar φ) (barMap r0 vStar p) = partialV D φ p ∧
      barTheta r0 vStar D r φ (barMap r0 vStar p) = Model2.renormDvPhi D r φ p ∧
      barG r0 vStar D Ω2 r (barMap r0 vStar p) *
        derivWithin (incomingGauge r0 vStar) (Ico 0 vStar) p.1 = Model2.renormLapse D Ω2 r p) := by
  exact bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 lam hm
    (bpRed_background hΛ hvStar ⟨hD₀Dom, hm0⟩ hblow lam hm).2.2.1

end CriticalCollapse.Bpx292
