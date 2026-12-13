module

public import CriticalCollapse.Proofs.BpChainC.LocalConeMatching

@[expose] public section
namespace CriticalCollapse.BpChainC.General
open Set Filter Topology Model2 Bpx292

/-- BP-PERT-LOC,: the actual maximal
barred development contains a positive-height regular rectangle over each
compact incoming segment. Its two radii have a common positive lower bound.
Both the rectangle and the bound are constructed after lambda. -/
theorem bpPertLoc_regular_box {p : ℕ} {Λ R vStar : ℝ} (hΛ : Λ < 0)
    (hvStar : vStar ∈ Ioo 0 (2*R)) {φ₀ : ℝ → ℝ}
    {D₀ D : Set (ℝ × ℝ)} {Ω0 r0 φ0Dev O r phi : ℝ × ℝ → ℝ}
    (hm0 : IsMaximalDevelopment 3 Λ R φ₀ D₀ Ω0 r0 φ0Dev)
    (hD₀Dom : D₀ = {q ∈ domainOfDependence R | q.1 < vStar})
    (hNotrap : ∀ q ∈ D₀, 0 < partialV D₀ r0 q)
    (hBlowup : Tendsto (fun s => φ0Dev (s,s)) (𝓝[<] vStar) atTop)
    (lam : ℝ) (hm : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar lam) D O r phi)
    {uTop : ℝ} (huTop : uTop ∈ Ico (-vStar) 0) :
    ∃ sigma ∈ Ioc (0 : ℝ) (min 1 (2*R-vStar)), ∃ rho > 0,
      Icc (-vStar) uTop ×ˢ Icc 0 sigma ⊆ barD r0 vStar D ∧
      Icc (-vStar) uTop ×ˢ Icc 0 sigma ⊆ barD r0 vStar D₀ ∧
      ∀ q ∈ Icc (-vStar) uTop ×ˢ Icc 0 sigma,
        rho ≤ barPull r0 vStar r q ∧ rho ≤ barPull r0 vStar r0 q ∧
        0 < partialV (barD r0 vStar D) (barPull r0 vStar r) q ∧
        0 < partialV (barD r0 vStar D₀) (barPull r0 vStar r0) q := by
  have red := bpRed_background hΛ hvStar ⟨hD₀Dom,hm0⟩ hBlowup lam hm
  have matching := bpPertLoc_incoming_matching hΛ hvStar hm0 hD₀Dom hNotrap hBlowup lam hm
  have cov := (bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm red.2.2.1).1
  have hDu0 : ∀ q ∈ D₀, q.1 < vStar := by intro q hq; rw [hD₀Dom] at hq; exact hq.2
  have h00 : phiLam p φ₀ vStar 0 = φ₀ := by funext x; simp [phiLam]
  have hm00 : IsMaximalDevelopment 3 Λ R (phiLam p φ₀ vStar 0) D₀ Ω0 r0 φ0Dev := h00.symm ▸ hm0
  have cov0 := bpGauge_covariance_of_domain hΛ hvStar hD₀Dom hm0 hm00 hDu0
  have hbase : Icc (-vStar) uTop ×ˢ Icc (0 : ℝ) 0 ⊆ barD r0 vStar D := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    have he : v=0 := le_antisymm hv.2 hv.1
    subst v
    exact (matching u ⟨hu.1,hu.2.trans_lt huTop.2⟩).1
  obtain ⟨wBig,hwBig,hKD⟩ := bar_box_height_extension hΛ hvStar hm0 hD₀Dom hm.1 red.2.2.1 huTop
    (le_refl 0) (by linarith [hvStar.2]) hbase
  have hE := bar_background_domain hΛ hvStar hm0 hD₀Dom
  let S := Icc (-vStar) uTop ×ˢ Icc 0 wBig
  have hKE : S ⊆ barD r0 vStar D₀ := by
    intro q hq
    rw [hE]
    exact ⟨⟨hq.1.1,hq.1.2.trans_lt huTop.2⟩,hq.2.1,hq.2.2.trans hwBig.2⟩
  let rho := -uTop/4
  have hrho : 0 < rho := by dsimp [rho]; linarith [huTop.2]
  let f : Fin 3 → ℝ × ℝ → ℝ := ![fun q => -barPull r0 vStar r q,
    fun q => -barPull r0 vStar r0 q,
    fun q => -partialV (barD r0 vStar D) (barPull r0 vStar r) q]
  let g : Fin 3 → ℝ × ℝ → ℝ := ![fun _ => -rho,fun _ => -rho,fun _ => 0]
  have hf : ∀ i, ContinuousOn (f i) S := by
    intro i
    fin_cases i
    · exact (cov.2.2.2.1.continuousOn.mono hKD).neg
    · exact (cov0.1.2.2.2.1.continuousOn.mono hKE).neg
    · exact ((DoubleNull.contDiffOn_partialV (n := 0) (cov.2.2.2.1.of_le (by norm_num))
        cov.2.1).continuousOn.mono hKD).neg
  have hg : ∀ i, ContinuousOn (g i) S := by
    intro i
    fin_cases i <;>
      exact continuousOn_const
  have hgap : ∀ i, ∀ u ∈ Icc (-vStar) uTop, f i (u,0) < g i (u,0) := by
    intro i u hu
    have hh := matching u ⟨hu.1,hu.2.trans_lt huTop.2⟩
    fin_cases i
    · change -barPull r0 vStar r (u,0) < -rho
      rw [hh.2.1]
      dsimp [rho]
      linarith [hu.2,huTop.2]
    · change -barPull r0 vStar r0 (u,0) < -rho
      rw [hh.2.2.1]
      dsimp [rho]
      linarith [hu.2,huTop.2]
    · change -partialV (barD r0 vStar D) (barPull r0 vStar r) (u,0) < 0
      linarith only [hh.2.2.2.2.2.2.2]
  obtain ⟨w,hw,hregular⟩ := bpPert_finite_gap_extension_on hwBig.1 f g hf hg hgap
  let sigma := min 1 w
  have hsigma : 0 < sigma := lt_min zero_lt_one hw.1
  have hsigw : sigma ≤ wBig := (min_le_right _ _).trans hw.2
  refine ⟨sigma,⟨hsigma,le_min (min_le_left _ _) (hsigw.trans hwBig.2)⟩,rho,hrho,
    (fun q hq => hKD ⟨hq.1,hq.2.1,hq.2.2.trans hsigw⟩),
    (fun q hq => hKE ⟨hq.1,hq.2.1,hq.2.2.trans hsigw⟩),?_⟩
  intro q hq
  have hqw : q ∈ Icc (-vStar) uTop ×ˢ Icc 0 w := ⟨hq.1,hq.2.1,hq.2.2.trans (min_le_right _ _)⟩
  have h0 := hregular q hqw 0
  have h1 := hregular q hqw 1
  have h2 := hregular q hqw 2
  change -barPull r0 vStar r q < -rho at h0
  change -barPull r0 vStar r0 q < -rho at h1
  change -partialV (barD r0 vStar D) (barPull r0 vStar r) q < 0 at h2
  refine ⟨by linarith only [h0],by linarith only [h1],by linarith only [h2],?_⟩
  obtain ⟨z,⟨hz,hzv⟩,heq⟩ := hKE ⟨hq.1,hq.2.1,hq.2.2.trans hsigw⟩
  have hdv := (cov0.2 z hz hzv).2.2.1
  rw [← heq,hdv]
  exact hNotrap z hz

end CriticalCollapse.BpChainC.General
