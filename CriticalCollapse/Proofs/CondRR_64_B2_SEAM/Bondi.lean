module

public import CriticalCollapse.Proofs.CondRR_64_B2_SEAM.SideTraces

@[expose] public section

namespace CriticalCollapse.Cond

open Set Filter DoubleNull RrChainC Gt36
open scoped Topology

set_option autoImplicit false

private theorem bondiReadings_local {S D : Set (ℝ × ℝ)}
    {Ω r φ : ℝ × ℝ → ℝ} (hSD : S ⊆ D)
    (hLocal : ∀ q ∈ S, S ∈ 𝓝[D] q) (k : ℕ) :
    EqOn ((radialOperator S r)^[k] (bondiGamma S Ω r))
      ((radialOperator D r)^[k] (bondiGamma D Ω r)) S ∧
    EqOn ((radialOperator S r)^[k] (bondiGammabar S r))
      ((radialOperator D r)^[k] (bondiGammabar D r)) S ∧
    EqOn ((radialOperator S r)^[k] φ) ((radialOperator D r)^[k] φ) S ∧
    EqOn ((radialOperator S r)^[k] (partialU S φ))
      ((radialOperator D r)^[k] (partialU D φ)) S := by
  have hDeriv {f : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (hq : q ∈ S) :
      fderivWithin ℝ f S q = fderivWithin ℝ f D q := by
    have heq : 𝓝[S] q = 𝓝[D] q := by
      rw [← inter_eq_left.mpr hSD,nhdsWithin_inter_of_mem (hLocal q hq)]
    exact fderivWithin_congr_set (nhdsWithin_eq_iff_eventuallyEqSet.mp heq)
  have hV {f : ℝ × ℝ → ℝ} : EqOn (partialV S f) (partialV D f) S := by
    intro q hq
    unfold partialV
    rw [hDeriv hq]
  have hU {f : ℝ × ℝ → ℝ} : EqOn (partialU S f) (partialU D f) S := by
    intro q hq
    unfold partialU
    rw [hDeriv hq]
  have hIter : ∀ (j : ℕ) {f₁ f₂ : ℝ × ℝ → ℝ}, EqOn f₁ f₂ S →
      EqOn ((radialOperator S r)^[j] f₁) ((radialOperator D r)^[j] f₂) S := by
    intro j
    induction j with
    | zero => intro _ _ h; exact h
    | succ j ih =>
      intro f₁ f₂ h q hq
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      change (partialV S r q)⁻¹ * partialV S ((radialOperator S r)^[j] f₁) q =
        (partialV D r q)⁻¹ * partialV D ((radialOperator D r)^[j] f₂) q
      rw [hV hq,partialV_congr (ih h) hq,hV hq]
  refine ⟨hIter k ?_,hIter k ?_,hIter k (fun _ _ => rfl),hIter k hU⟩
  · intro q hq
    unfold bondiGamma
    rw [hV hq]
  · intro q hq
    unfold bondiGammabar
    rw [hU hq]

/-- The corrected Bondi traces require positive radius in a neighborhood
of the seam point. Degenerate radius at a remote boundary of the strip
does not affect the trace. -/
theorem rr64b2Seam_localBondiTraces
    {E B D : Set (ℝ × ℝ)} {J K : Set ℝ} {F Fi : ℝ → ℝ}
    {Ω r φ ΩHat rHat φHat : ℝ × ℝ → ℝ} {Λ : ℝ}
    (C : IsNullReparam 4 id id F Fi univ univ J K B D)
    (hSub : B ⊆ E) (hBU : UniqueDiffOn ℝ B)
    (hSol : IsDoubleNullSolution 3 Λ E Ω r φ) (hDense : E ⊆ closure (interior E))
    (hv : ∀ q ∈ E, 0 < partialV E r q)
    (hΩHat : ∀ q ∈ B, ΩHat (q.1,F q.2) = derivWithin Fi K (F q.2)*Ω q)
    (hrHat : ∀ q ∈ B, rHat (q.1,F q.2) = r q)
    (hφHat : ∀ q ∈ B, φHat (q.1,F q.2) = φ q)
    (k : ℕ) (hk : k ≤ 3) {p : ℝ × ℝ} (hp : p ∈ E) (hpJ : p.2 ∈ J) (hrp : 0 < r p) :
    let qHat := (p.1,F p.2)
    Tendsto ((radialOperator D rHat)^[k] (bondiGamma D ΩHat rHat)) (𝓝[D] qHat)
      (𝓝 (((radialOperator E r)^[k] (bondiGamma E Ω r)) p)) ∧
    Tendsto ((radialOperator D rHat)^[k] (bondiGammabar D rHat)) (𝓝[D] qHat)
      (𝓝 (((radialOperator E r)^[k] (bondiGammabar E r)) p)) ∧
    Tendsto ((radialOperator D rHat)^[k] φHat) (𝓝[D] qHat)
      (𝓝 (((radialOperator E r)^[k] φ) p)) ∧
    Tendsto ((radialOperator D rHat)^[k] (partialU D φHat)) (𝓝[D] qHat)
      (𝓝 (((radialOperator E r)^[k] (partialU E φ)) p)) := by
  intro qHat
  have hNear : {q | 0 < r q} ∈ 𝓝[E] p :=
    (hSol.2.2.2.1.continuousOn p hp).tendsto (Ioi_mem_nhds hrp)
  obtain ⟨N,hN,hNpos⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hNear
  let O := interior N
  have hpO : p ∈ O := mem_interior_iff_mem_nhds.mpr hN
  have hO : IsOpen O := isOpen_interior
  let E₀ := E ∩ O
  let B₀ := B ∩ O
  let P := fun q : ℝ × ℝ => (q.1,F q.2)
  let D₀ := P '' B₀
  let w := fun x : ℝ × ℝ => (x.1,Fi x.2)
  have hE₀ : E₀ ⊆ E := inter_subset_left
  have hB₀ : B₀ ⊆ B := inter_subset_left
  have hD₀ : D₀ ⊆ D := C.image ▸ image_mono hB₀
  have hEDense : E₀ ⊆ closure (interior E₀) := by
    change E ∩ O ⊆ closure (interior (E ∩ O))
    rw [interior_inter,hO.interior_eq]
    exact (inter_subset_inter_left _ hDense).trans hO.closure_inter
  have hW : ContinuousOn w (Prod.snd ⁻¹' K) := continuousOn_fst.prodMk
    (C.hg.contDiffOn_inv.continuousOn.comp continuousOn_snd (fun _ hq => hq))
  have hWD : ContinuousOn w D := hW.mono fun _ hx => (C.mem hx).2.2.2
  have hD₀E : D₀ = D ∩ w ⁻¹' O := by
    ext x
    constructor
    · rintro ⟨q,hq,rfl⟩
      have hmem := C.mem_image hq.1
      exact ⟨hmem.1,by change w (P q) ∈ O; rw [show w (P q) = q from hmem.2]; exact hq.2⟩
    · rintro ⟨hx,hxO⟩
      obtain ⟨hwb,hP,_,_⟩ := C.mem hx
      exact ⟨w x,⟨hwb,hxO⟩,hP⟩
  have hDlocal : ∀ x ∈ D₀, D₀ ∈ 𝓝[D] x := by
    intro x hx
    rw [hD₀E] at hx ⊢
    exact inter_mem self_mem_nhdsWithin ((hWD x hx.1).tendsto (hO.mem_nhds hx.2))
  have hElocal : ∀ x ∈ E₀, E₀ ∈ 𝓝[E] x := fun x hx =>
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hx.2))
  have hqHatD₀ : D₀ ∈ 𝓝[D] qHat := by
    rw [hD₀E]
    have hQ : qHat ∈ Prod.snd ⁻¹' K := C.hg.mapsTo hpJ
    have hwq : w qHat = p := Prod.ext rfl (C.hg.leftInvOn hpJ)
    rw [← hwq] at hpO
    exact inter_mem self_mem_nhdsWithin (((hW qHat hQ).mono
      (fun _ hx => (C.mem hx).2.2.2)).tendsto (hO.mem_nhds hpO))
  have hFilters : 𝓝[D₀] qHat = 𝓝[D] qHat := by
    simpa only [inter_eq_left.mpr hD₀] using nhdsWithin_inter_of_mem hqHatD₀
  let C₀ : IsNullReparam 4 id id F Fi univ univ J K B₀ D₀ :=
    ⟨C.hf,C.hg,fun _ hq => C.sub hq.1,rfl⟩
  have hSol₀ := Model2.isDoubleNullSolution_mono hSol hE₀ (hSol.2.1.inter hO)
  have hSub₀ : B₀ ⊆ E₀ := fun _ hq => ⟨hSub hq.1,hq.2⟩
  have hTra := rr64b2Seam_bondiJointTraces C₀ hSub₀
    (hBU.inter hO) hSol₀ hEDense
    (fun q hq => hNpos ⟨interior_subset hq.2,hq.1⟩)
    (fun q hq => by
      have hEq : partialV E₀ r q = partialV E r q := by
        unfold partialV
        rw [fderivWithin_inter (hO.mem_nhds hq.2)]
      rw [hEq]
      exact hv q hq.1)
    (fun q hq => hΩHat q hq.1) (fun q hq => hrHat q hq.1) (fun q hq => hφHat q hq.1)
    k hk (show p ∈ E₀ from ⟨hp,hpO⟩)
  have hDE := bondiReadings_local (Ω := ΩHat) (r := rHat) (φ := φHat) hD₀ hDlocal k
  have hEE := bondiReadings_local (Ω := Ω) (r := r) (φ := φ) hE₀ hElocal k
  have move {f₀ f : ℝ × ℝ → ℝ} {y : ℝ} (h : EqOn f₀ f D₀)
      (hf : Tendsto (fun q : ℝ × ℝ => f₀ (P q)) (𝓝[B₀] p) (𝓝 y)) :
      Tendsto f (𝓝[D] qHat) (𝓝 y) := by
    rw [← hFilters]
    exact (rr64b2Seam_tendsto_imageSide C₀ hpJ hf).congr'
      (Eventually.mono self_mem_nhdsWithin fun _ hx => h hx)
  have hp₀ : p ∈ E₀ := ⟨hp,hpO⟩
  exact ⟨hEE.1 hp₀ ▸ move hDE.1 hTra.1,
    hEE.2.1 hp₀ ▸ move hDE.2.1 hTra.2.1,
    hEE.2.2.1 hp₀ ▸ move hDE.2.2.1 hTra.2.2.1,
    hEE.2.2.2 hp₀ ▸ move hDE.2.2.2 hTra.2.2.2⟩

end CriticalCollapse.Cond
