module

public import CriticalCollapse.Proofs.B0ChainA.JetLocal
public import CriticalCollapse.Proofs.Model2.Restrict

@[expose] public section

set_option autoImplicit false

namespace CriticalCollapse.B0ChainA

open Set Filter Topology B0 B0.Hyp51

/-- Graph node B0-JET#transport-system:
local rectangles for the actual curved Region II union C0minus derivative domain.
The only analytic input is the landed REG41 local source solution. -/
theorem jet_background_local {n : ℕ} (hn : 1 ≤ n) {Λ a : ℝ}
    (hΛ : Λ < 0) (ha : a < 0) {r l φ : ℝ × ℝ → ℝ}
    (h : ConeInputs n Λ a r l φ) :
    ∀ u ∈ Ico a 0, ∃ Q : Rectangle,
      (u,0) ∈ Q.domain ∧ Inputs Q Λ r l φ ∧
      (toUV n '' regionII n Λ a ∪ coneC0minus a) =ᶠ[𝓝 (u,0)] Q.domain ∧
      Q.I =ᶠ[𝓝 u] Ico a 0 := by
  intro u hu
  obtain ⟨u1,huu1,hu10⟩ := exists_between hu.2
  have hau1 : a < u1 := hu.1.trans_lt huu1
  have hVC : b0VC n Λ u1 < 0 := b0Vchart_neg (b0vC_neg n hΛ hu10)
  obtain ⟨V1,hCV,hV0⟩ := exists_between hVC
  let Q := closedRectangle a u1 V1 hau1 hV0
  refine ⟨Q,⟨⟨hu.1,huu1.le⟩,hV0.le,le_rfl⟩,
    h u1 hau1 hu10 V1 hCV hV0,?_,?_⟩
  · exact (background_domain_local hn hΛ ha hu).trans
      (cone_local_domain ha hu10 hau1 hV0 huu1).symm
  · filter_upwards [eventually_lt_nhds huu1] with s hs
    apply propext
    change (a ≤ s ∧ s ≤ u1) ↔ (a ≤ s ∧ s < 0)
    constructor
    · intro hh; exact ⟨hh.1,hs.trans hu10⟩
    · intro hh; exact ⟨hh.1,hs.le⟩

/-- Graph node B0-JET#transport-system:
local positive-radius exterior rectangles exist at every cone point from E1
and positive order-zero cone radius. No positivity away from the cone and no
extra smallness threshold is required. -/
theorem jet_exterior_local {a V0 Λ : ℝ} (hV0 : 0 < V0)
    {Ω r φ : ℝ × ℝ → ℝ}
    (h : IsDoubleNullSolution 3 Λ (Ico a 0 ×ˢ Icc 0 V0) Ω r φ)
    (hr : ∀ u ∈ Ico a 0, 0 < r (u,0)) :
    ∀ u ∈ Ico a 0, ∃ Q : Rectangle,
      (u,0) ∈ Q.domain ∧ Inputs Q Λ r (fun p => Real.log (Ω p)) φ ∧
      (Ico a 0 ×ˢ Icc 0 V0) =ᶠ[𝓝 (u,0)] Q.domain ∧
      Q.I =ᶠ[𝓝 u] Ico a 0 := by
  intro u hu
  let D := Ico a 0 ×ˢ Icc 0 V0
  have hp : (u,0) ∈ D := ⟨hu,le_rfl,hV0.le⟩
  have hrc := h.2.2.2.1.continuousOn (u,0) hp
  obtain ⟨δ,hδ,hδr⟩ := Metric.continuousWithinAt_iff.mp hrc
    (r (u,0) / 2) (half_pos (hr u hu))
  let du := min (δ / 2) (-u / 2)
  let dV := min (δ / 2) (V0 / 2)
  have hdu : 0 < du := lt_min (half_pos hδ) (by linarith [hu.2])
  have hdV : 0 < dV := lt_min (half_pos hδ) (half_pos hV0)
  have hduδ : du < δ := (min_le_left _ _).trans_lt (by linarith)
  have hdVδ : dV < δ := (min_le_left _ _).trans_lt (by linarith)
  have hdu0 : u + du < 0 := by have := min_le_right (δ/2) (-u/2); dsimp [du]; linarith
  have hdVV : dV < V0 := (min_le_right _ _).trans_lt (by linarith)
  have hlo : max a (u-du) ≤ u := max_le hu.1 (by linarith)
  let Q : Rectangle := {
    I := Icc (max a (u-du)) (u+du)
    J := Icc 0 dV
    ordI := ordConnected_Icc
    ordJ := ordConnected_Icc
    nontrivialI := ⟨u,⟨hlo,by linarith⟩,u+du,⟨by linarith,le_rfl⟩,by linarith⟩
    nontrivialJ := ⟨0,⟨le_rfl,hdV.le⟩,dV,⟨hdV.le,le_rfl⟩,hdV.ne⟩ }
  have hQD : Q.domain ⊆ D := by
    intro p hp
    exact ⟨⟨(le_max_left _ _).trans hp.1.1,hp.1.2.trans_lt hdu0⟩,
      hp.2.1,hp.2.2.trans hdVV.le⟩
  have hQpos : ∀ p ∈ Q.domain, 0 < r p := by
    intro p hp
    have hdist : dist p (u,0) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]
      constructor
      · rw [abs_lt]
        have hh := (le_max_right a (u-du)).trans hp.1.1
        constructor <;> linarith [hp.1.2]
      · rw [abs_of_nonneg hp.2.1]
        exact hp.2.2.trans_lt hdVδ
    have hh := hδr (hQD hp) hdist
    rw [Real.dist_eq,abs_lt] at hh
    linarith [hr u hu]
  refine ⟨Q,⟨⟨hlo,by linarith⟩,le_rfl,hdV.le⟩,
    inputs_of_solution (Model2.isDoubleNullSolution_mono h hQD Q.unique) hQpos,?_,?_⟩
  · have huL : ∀ᶠ p : ℝ × ℝ in 𝓝 (u,0), u-du < p.1 :=
      continuousAt_const.eventually_lt continuousAt_fst (by linarith)
    have huR : ∀ᶠ p : ℝ × ℝ in 𝓝 (u,0), p.1 < u+du :=
      continuousAt_fst.eventually_lt continuousAt_const (by linarith)
    have hVR : ∀ᶠ p : ℝ × ℝ in 𝓝 (u,0), p.2 < dV :=
      continuousAt_snd.eventually_lt continuousAt_const hdV
    filter_upwards [huL,huR,hVR] with p hpL hpR hpV
    apply propext
    constructor
    · intro hh
      exact ⟨⟨max_le hh.1.1 hpL.le,hpR.le⟩,hh.2.1,hpV.le⟩
    · intro hh
      exact hQD hh
  · filter_upwards [eventually_gt_nhds (show u-du < u by linarith),
      eventually_lt_nhds (show u < u+du by linarith)] with s hsL hsR
    apply propext
    change (max a (u-du) ≤ s ∧ s ≤ u+du) ↔ (a ≤ s ∧ s < 0)
    constructor
    · intro hh; exact ⟨(le_max_left _ _).trans hh.1,hh.2.trans_lt hdu0⟩
    · intro hh; exact ⟨max_le hh.1 hsL.le,hsR.le⟩

end CriticalCollapse.B0ChainA
