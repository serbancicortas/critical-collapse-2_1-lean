module

public import CriticalCollapse.Proofs.Ria279.UniformInputsSeven

@[expose] public section
namespace CriticalCollapse.Ria279
open Set Ri211 Riabc272 Rij276 DoubleNull
open scoped ContDiff

/-- Graph node RR-63A-U, clause (i) (RR-63A-CLOSE L48–52):
one positive cutoff gives the unique classical C2 centre-data solution
for every admissible parameter. It solves the system at all orders on the
closed domain, including the initial edge and Gamma. -/
theorem rr63aU_existence7 {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∀ c K uIn : ℝ,
      (c^2,K) ∈ campaignParameters n Λ → uIn < 0 → |uIn| ≤ U →
      ∃ Ω r φ : ℝ × ℝ → ℝ,
        (∀ k : ℕ, 2 ≤ k → IsDoubleNullSolution k Λ (regionK (c^2) K uIn) Ω r φ) ∧
        HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) Ω r φ ∧
        ContDiffOn ℝ ∞ Ω (regionK (c^2) K uIn) ∧
        ContDiffOn ℝ ∞ r (regionK (c^2) K uIn) ∧
        ContDiffOn ℝ ∞ φ (regionK (c^2) K uIn) ∧
        ∀ Ω' r' φ' : ℝ × ℝ → ℝ,
          IsDoubleNullSolution 2 Λ (regionK (c^2) K uIn) Ω' r' φ' →
          HasCenterData (regionK (c^2) K uIn) (phiCenterLog c) Ω' r' φ' →
          EqOn Ω Ω' (regionK (c^2) K uIn) ∧ EqOn r r' (regionK (c^2) K uIn) ∧
            EqOn φ φ' (regionK (c^2) K uIn) := by
  obtain ⟨C0,hC0,U,hU,hU1,HI⟩ := rr63aU_inputs7 hn hΛ
  refine ⟨U,hU,hU1,?_⟩
  intro c K uIn hparam huIn huCut
  have hpar := (riaBc_campaign_compact (by omega : 2 ≤ n) hΛ).2 hparam
  obtain ⟨hT,HI⟩ := HI c K uIn hparam huIn huCut
  have hcut := huCut.trans hT
  obtain ⟨Ω,r,φ,hs,hpos,hcentre,huniq⟩ := riaBc_exists_unique hΛ hpar.1 hpar.2.1 hpar.2.2 huIn hcut
  obtain ⟨_,_,_,hdata,hΩ,hr,hφ,_⟩ := HI Ω r φ hs hpos hcentre
  refine ⟨Ω,r,φ,?_,hdata,hΩ,hr,hφ,?_⟩
  · intro k hk
    exact ⟨hk,hs.2.1,hΩ.of_le (by simp),hr.of_le (by simp),hφ.of_le (by simp),hs.2.2.2.2.2⟩
  · intro Ω' r' φ' hs' hd'
    apply huniq Ω' r' φ' hs'
    · intro p hp hlt
      exact lt_of_le_of_ne (hd'.1 p hp).1 (fun he => hlt.ne ((hd'.1 p hp).2.mp he.symm))
    · intro t ht
      have hh := hd'.2 (t,t) ht rfl
      exact ⟨(hd'.1 (t,t) ht).2.mpr rfl,hh.1,hh.2.2.2.2.1,hh.2.1⟩

end CriticalCollapse.Ria279
