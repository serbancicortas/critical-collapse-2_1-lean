module

public import CriticalCollapse.Proofs.Ria279.UniformRootSeven
public import CriticalCollapse.Proofs.P52gData.StripDomain

@[expose] public section

namespace CriticalCollapse.MiscBGB

open Set Ri211 Ria279 Riabc272 P52gData

/-- BG-STRIP proof intermediate: the
general-K Region I is a centre-saturated subset of u<=v<0, so the
landed strip-uniqueness theorem applies there in the normalized gauge.
This helper leaves the two source-class adapters explicit. -/
theorem bgStrip_classGamma {Λ c K uIn : ℝ} {F : ℝ → ℝ}
    {O r φ Ob rb φb : ℝ × ℝ → ℝ} (hΛ : Λ < 0) (hK : 0 < K)
    (h : ClassGamma Λ (regionK (c ^ 2) K uIn) F O r φ)
    (hb : ClassGamma Λ (regionK (c ^ 2) K uIn) F Ob rb φb) :
    EqOn O Ob (regionK (c ^ 2) K uIn) ∧
    EqOn r rb (regionK (c ^ 2) K uIn) ∧
    EqOn φ φb (regionK (c ^ 2) K uIn) := by
  have hD : regionK (c ^ 2) K uIn ⊆ {p | p.1 ≤ p.2 ∧ p.2 < 0} := by
    intro p hp
    exact ⟨hp.2.2.1, hp.2.2.2.trans_lt (neg_neg_of_pos
      (mul_pos hK (Real.rpow_pos_of_pos (abs_pos.mpr hp.2.1.ne) _)))⟩
  have hsat : CentreSaturated (regionK (c ^ 2) K uIn) :=
    fun _ hp => riaEs_region_triangle (sq_nonneg c) hK hp
  have heq := stripUniq hΛ hD hsat h hb
  refine ⟨fun p hp => congrArg Prod.fst (heq hp),
    fun p hp => congrArg (fun x => x.2.1) (heq hp),
    fun p hp => congrArg (fun x => x.2.2) (heq hp)⟩

/-- BG-STRIP / U9-BG proof intermediate:
the uniform Region I export gives one common positive threshold
on the full parameter box, and uniqueness for every pair of
C2 normalized centre-data solutions. This is the uniqueness adapter;
identifying the background solution on the enlarged domain and
data still requires the gluing predecessor. -/
theorem bgStrip_uniformUniqueness {n : ℕ} {Λ : ℝ} (hn : 4 ≤ n) (hΛ : Λ < 0) :
    ∃ U > 0, U ≤ 1 ∧ ∀ c K uIn : ℝ,
      (c ^ 2, K) ∈ campaignParameters n Λ → uIn < 0 → |uIn| ≤ U →
      ∀ O r φ Ob rb φb : ℝ × ℝ → ℝ,
        IsDoubleNullSolution 2 Λ (regionK (c ^ 2) K uIn) O r φ →
        HasCenterData (regionK (c ^ 2) K uIn) (phiCenterLog c) O r φ →
        IsDoubleNullSolution 2 Λ (regionK (c ^ 2) K uIn) Ob rb φb →
        HasCenterData (regionK (c ^ 2) K uIn) (phiCenterLog c) Ob rb φb →
        EqOn O Ob (regionK (c ^ 2) K uIn) ∧
        EqOn r rb (regionK (c ^ 2) K uIn) ∧
        EqOn φ φb (regionK (c ^ 2) K uIn) := by
  obtain ⟨C0, _, C, _, U, hU, hU1, h⟩ := rr63aU hn hΛ
  refine ⟨U, hU, hU1, ?_⟩
  intro c K uIn hparam huIn hcut O r φ Ob rb φb hs hd hsb hdb
  obtain ⟨O0, r0, φ0, _, _, _, _, _, huniq, _⟩ := h c K uIn hparam huIn hcut
  obtain ⟨hO, hr, hφ⟩ := huniq O r φ hs hd
  obtain ⟨hOb, hrb, hφb⟩ := huniq Ob rb φb hsb hdb
  exact ⟨fun p hp => (hO hp).symm.trans (hOb hp),
    fun p hp => (hr hp).symm.trans (hrb hp),
    fun p hp => (hφ hp).symm.trans (hφb hp)⟩

/-- U9-BG proof intermediate: equality
of source fields transfers every mixed within-domain jet, including
boundary points, without extending the fields off their domain. -/
theorem u9Bg_jetTransfer {D : Set (ℝ × ℝ)} {f g : ℝ × ℝ → ℝ}
    (h : EqOn f g D) (j k : ℕ) :
    EqOn ((partialU D)^[j] ((partialV D)^[k] f))
      ((partialU D)^[j] ((partialV D)^[k] g)) D := by
  have hv := Calc.iterate_partialV_congr k h
  induction j with
  | zero => exact hv
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact fun p hp => Calc.partialU_congr ih hp

end CriticalCollapse.MiscBGB
