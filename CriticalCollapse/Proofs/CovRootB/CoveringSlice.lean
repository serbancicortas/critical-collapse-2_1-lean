module

public import CriticalCollapse.Proofs.CovRootB.Background
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section
namespace CriticalCollapse.CovRootB
open Set Filter Topology B0 Elem

section Background
variable {n : ℕ} (hn : 4 ≤ n) {Λ kappa CE uIn V0 : ℝ}
    {O r phi Ominus rminus phiminus : ℝ × ℝ → ℝ}
    (hkappa : 0 < kappa) (hCE : 0 < CE)
    (hsmall : |uIn| ≤ min (1 / 2) ((kappa / (4 * CE)) ^ (1 / (2 - b0alpha n))))
    (hB0IN51 :
      IsDoubleNullSolution 3 Λ (regionExt uIn V0) O r phi ∧
      EqOn O Ominus (coneC0minus uIn) ∧ EqOn r rminus (coneC0minus uIn) ∧
      EqOn phi phiminus (coneC0minus uIn) ∧
      ∀ p ∈ regionExt uIn V0,
        CE⁻¹ * |Real.log (-p.1)| ≤ |phi p| ∧ |phi p| ≤ CE * |Real.log (-p.1)| ∧
        CE⁻¹ * |p.1|⁻¹ ≤ |partialU (regionExt uIn V0) phi p| ∧
        |partialU (regionExt uIn V0) phi p| ≤ CE * |p.1|⁻¹ ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] phi) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) phi))) p| ≤
              CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)) ∧
        |r p + p.1 / 2| ≤ CE * |p.1| ^ (b0c n ^ 2 + 2) ∧
        |partialU (regionExt uIn V0) r p + 1 / 2| ≤
          CE * |p.1| ^ (b0c n ^ 2 + 1) ∧
        |partialV (regionExt uIn V0) r p - kappa / 2 * |p.1| ^ (b0c n ^ 2 + 2)| ≤
          CE * |p.1| ^ (b0c n ^ 2 + 2) * |p.1| ^ (2 - b0alpha n) ∧
        (∀ i : ℕ, i ≤ 4 → |((partialV (regionExt uIn V0))^[i] r) p| ≤
          CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1) + 1)) ∧
        |partialU (regionExt uIn V0) r p| ≤ CE ∧
        (∀ i : ℕ, 1 ≤ i → i ≤ 4 →
          |((partialV (regionExt uIn V0))^[i - 1]
            (partialU (regionExt uIn V0) (partialV (regionExt uIn V0) r))) p| ≤
              CE * |p.1| ^ ((i : ℝ) * (b0c n ^ 2 + 1))) ∧
        CE⁻¹ * |p.1| ^ (b0c n ^ 2) ≤ O p ∧ O p ≤ CE * |p.1| ^ (b0c n ^ 2) ∧
        |partialU (regionExt uIn V0) O p| ≤ CE * |p.1| ^ (b0c n ^ 2 - 1) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j] (fun q => Real.log (O q))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1))) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ 3 →
          |((partialV (regionExt uIn V0))^[j - 1]
            (partialU (regionExt uIn V0)
              (partialV (regionExt uIn V0) (fun q => Real.log (O q))))) p| ≤
            CE * |p.1| ^ ((j : ℝ) * (b0c n ^ 2 + 1) - 1)))


include hB0IN51 in
/-- Graph node COV-ROOT (COVERING L.51–77, L.335–336): the fixed
background slice has positive initial radius and covers every smaller
positive radius. Both continuity and collapse at u=0 are derived from the
full B0-IN51 conclusion; no COV-IVT or COV-R0 premise is assumed. -/
theorem covRoot_coveringFromBackground_of_inputs {Vflat : ℝ}
    (huIn : uIn < 0) (hflat : Vflat ∈ Icc 0 V0)
    (hB0_RPOS : ∀ p ∈ regionExt uIn V0,
      |p.1| / 2 ≤ r (p.1, 0) ∧ r (p.1, 0) ≤ r p) :
    0 < r (uIn, Vflat) ∧
    ∀ rIn ∈ Ioo 0 (r (uIn, Vflat)),
      ∃ u ∈ Ioo uIn 0, r (u, Vflat) = rIn := by
  have hmaps : MapsTo (fun u : ℝ => (u, Vflat)) (Ico uIn 0) (regionExt uIn V0) :=
    fun u hu => ⟨hu.1, hu.2, hflat⟩
  have hr : ContDiffOn ℝ 4 r (regionExt uIn V0) := hB0IN51.1.2.2.2.1
  have hc : ContinuousOn (fun u : ℝ => r (u, Vflat)) (Ico uIn 0) :=
    hr.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn hmaps
  have hlo : ∀ u ∈ Ico uIn 0, 0 ≤ r (u, Vflat) := by
    intro u hu
    have hb := hB0_RPOS (u, Vflat) (hmaps hu)
    exact (div_nonneg (abs_nonneg u) (by norm_num)).trans (hb.1.trans hb.2)
  have hup : ∀ u ∈ Ico uIn 0,
      r (u, Vflat) ≤ |u| / 2 + CE * |u| ^ (b0c n ^ 2 + 2) := by
    intro u hu
    have hh := (hB0IN51.2.2.2.2 (u, Vflat) (hmaps hu)).2.2.2.2.2.2.1
    have he := (abs_le.mp hh).2
    dsimp only at he
    rw [abs_of_neg hu.2] at he
    rw [abs_of_neg hu.2]
    linarith
  have hp : 0 < b0c n ^ 2 + 2 := by positivity
  have hbound : Continuous (fun u : ℝ => |u| / 2 + CE * |u| ^ (b0c n ^ 2 + 2)) :=
    (continuous_abs.div_const 2).add
      (continuous_const.mul ((Real.continuous_rpow_const hp.le).comp continuous_abs))
  have hbound0 : Tendsto (fun u : ℝ => |u| / 2 + CE * |u| ^ (b0c n ^ 2 + 2))
      (𝓝[<] 0) (𝓝 0) := by
    simpa [Real.zero_rpow hp.ne'] using
      (hbound.tendsto 0).mono_left nhdsWithin_le_nhds
  have hnearu : ∀ᶠ u in 𝓝[<] (0 : ℝ), u ∈ Ico uIn 0 := by
    filter_upwards [(eventually_gt_nhds huIn).filter_mono nhdsWithin_le_nhds,
      (show ∀ᶠ u in 𝓝[<] (0 : ℝ), u < 0 from eventually_mem_nhdsWithin)] with u hu hu0
    exact ⟨hu.le, hu0⟩
  have hlim : Tendsto (fun u : ℝ => r (u, Vflat)) (𝓝[<] 0) (𝓝 0) :=
    squeeze_zero' (hnearu.mono fun u hu => hlo u hu)
      (hnearu.mono fun u hu => hup u hu) hbound0
  have hinit := hB0_RPOS (uIn, Vflat) (hmaps ⟨le_rfl, huIn⟩)
  refine ⟨(div_pos (abs_pos.mpr huIn.ne) (by norm_num)).trans_le (hinit.1.trans hinit.2), ?_⟩
  intro rIn hrIn
  have hsmall : ∀ᶠ u in 𝓝[<] (0 : ℝ), r (u, Vflat) < rIn :=
    hlim.eventually (eventually_lt_nhds hrIn.1)
  obtain ⟨u', hu', hu'0, hru'⟩ :=
    ((eventually_gt_nhds huIn).filter_mono nhdsWithin_le_nhds |>.and
      ((show ∀ᶠ u in 𝓝[<] (0 : ℝ), u < 0 from eventually_mem_nhdsWithin).and hsmall)).exists
  obtain ⟨u, hu, heq⟩ := intermediate_value_Icc' hu'.le
    (hc.mono (fun x hx => ⟨hx.1, hx.2.trans_lt hu'0⟩))
    (show rIn ∈ Icc (r (u', Vflat)) (r (uIn, Vflat)) from ⟨hru'.le, hrIn.2.le⟩)
  refine ⟨u, ⟨?_, hu.2.trans_lt hu'0⟩, heq⟩
  exact lt_of_le_of_ne hu.1 (fun he => by subst u; exact hrIn.2.ne heq.symm)

end Background
end CriticalCollapse.CovRootB
